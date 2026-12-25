"""Tiny interpreter for pure helper functions (e.g. SplitStrings customs)."""
import math
from .lua_value import eval_binop, eval_unop, EvalError


class Fail(Exception):
    pass


class LuaTable(dict):
    def length(self):
        n = 0
        while (n + 1) in self:
            n += 1
        return n


class ReturnSignal(Exception):
    def __init__(self, values):
        self.values = values


def to_table(node_value):
    return node_value


def eval_function(fn, args, depth=0):
    """fn: function/localfunc/funcdecl node. args: python values. Returns list of values."""
    if depth > 8:
        raise Fail("too deep")
    env = {}
    params = list(fn.params)
    varargs = []
    for i, p in enumerate(params):
        env[p] = args[i] if i < len(args) else None
    if getattr(fn, "vararg", False):
        varargs = list(args[len(params):])
    try:
        _exec_block(fn.body, env, varargs, depth)
    except ReturnSignal as r:
        return r.values
    return []


def _exec_block(blk, env, varargs, depth):
    for st in blk.stmts:
        _exec_stmt(st, env, varargs, depth)


def _exec_stmt(st, env, varargs, depth):
    k = st.kind
    if k == "localdecl":
        vals = _eval_exprlist(st.exprs, env, varargs, depth)
        for i, nm in enumerate(st.names):
            env[nm] = vals[i] if i < len(vals) else None
    elif k == "assign":
        vals = _eval_exprlist(st.exprs, env, varargs, depth)
        for i, t in enumerate(st.targets):
            v = vals[i] if i < len(vals) else None
            _assign(t, v, env, varargs, depth)
    elif k == "callstmt":
        _eval(st.expr, env, varargs, depth)
    elif k == "return":
        raise ReturnSignal(_eval_exprlist(st.exprs, env, varargs, depth))
    elif k == "fornum":
        init = _eval(st.init, env, varargs, depth)
        limit = _eval(st.limit, env, varargs, depth)
        step = _eval(st.step, env, varargs, depth)
        if not all(isinstance(x, float) for x in (init, limit, step)):
            raise Fail("fornum non-number")
        v = init
        while (step > 0 and v <= limit) or (step <= 0 and v >= limit):
            env[st.var] = v
            _exec_block(st.body, env, varargs, depth)
            v += step
    elif k == "if":
        cond = _eval(st.cond, env, varargs, depth)
        if cond is not None and cond is not False:
            _exec_block(st.body, env, varargs, depth)
            return
        for el in st.elseifs:
            c = _eval(el.cond, env, varargs, depth)
            if c is not None and c is not False:
                _exec_block(el.body, env, varargs, depth)
                return
        if st.elsebody is not None:
            _exec_block(st.elsebody, env, varargs, depth)
    elif k == "do":
        _exec_block(st.body, env, varargs, depth)
    elif k == "while":
        guard = 0
        while True:
            cond = _eval(st.cond, env, varargs, depth)
            if cond is None or cond is False:
                break
            _exec_block(st.body, env, varargs, depth)
            guard += 1
            if guard > 100000:
                raise Fail("while loop too long")
    else:
        raise Fail(f"unsupported stmt {k}")


def _assign(t, v, env, varargs, depth):
    if t.kind == "var":
        env[t.name] = v
        return
    if t.kind == "index":
        base = _eval(t.base, env, varargs, depth)
        key = _eval(t.index, env, varargs, depth)
        if not isinstance(base, LuaTable):
            raise Fail("index assign on non-table")
        if v is None:
            base.pop(key, None)
        else:
            base[key] = v
        return
    raise Fail("bad target")


def _eval_exprlist(exprs, env, varargs, depth):
    out = []
    for i, e in enumerate(exprs):
        if i == len(exprs) - 1:
            vals = _eval_multi(e, env, varargs, depth)
            if vals is not None:
                out.extend(vals)
                continue
        out.append(_eval(e, env, varargs, depth))
    return out


def _eval_multi(e, env, varargs, depth):
    if e.kind == "vararg":
        return list(varargs)
    if getattr(e, "paren", False):
        return None
    if e.kind == "call":
        vals = _eval_call(e, env, varargs, depth)
        return vals
    return None


def _eval(e, env, varargs, depth):
    k = e.kind
    if k == "nil":
        return None
    if k == "bool":
        return e.value
    if k == "number":
        return e.value
    if k == "string":
        return e.value
    if k == "vararg":
        return varargs[0] if varargs else None
    if k == "var":
        if e.name not in env:
            raise Fail(f"unknown var {e.name}")
        return env[e.name]
    if k == "index":
        base = _eval(e.base, env, varargs, depth)
        key = _eval(e.index, env, varargs, depth)
        if isinstance(base, LuaTable):
            return base.get(key)
        if isinstance(base, bytes) and isinstance(key, float):
            idx = int(key)
            if 1 <= idx <= len(base):
                return bytes([base[idx - 1]])
            return None
        raise Fail("index non-table")
    if k == "binop":
        if e.op == "and":
            lv = _eval(e.left, env, varargs, depth)
            if lv is None or lv is False:
                return lv
            return _eval(e.right, env, varargs, depth)
        if e.op == "or":
            lv = _eval(e.left, env, varargs, depth)
            if lv is not None and lv is not False:
                return lv
            return _eval(e.right, env, varargs, depth)
        a = _eval(e.left, env, varargs, depth)
        b = _eval(e.right, env, varargs, depth)
        if isinstance(a, LuaTable) or isinstance(b, LuaTable):
            raise Fail("arith on table")
        try:
            return eval_binop(e.op, a, b)
        except EvalError as ex:
            raise Fail(str(ex))
    if k == "unop":
        a = _eval(e.expr, env, varargs, depth)
        if e.op == "#" and isinstance(a, LuaTable):
            return float(a.length())
        try:
            return eval_unop(e.op, a)
        except EvalError as ex:
            raise Fail(str(ex))
    if k == "table":
        t = LuaTable()
        pos = 0
        for en in e.entries:
            if en.key is None:
                # last entry may expand
                if en is e.entries[-1]:
                    vals = _eval_multi(en.value, env, varargs, depth)
                    if vals is not None:
                        for v in vals:
                            pos += 1
                            if v is not None:
                                t[pos] = v
                        continue
                pos += 1
                v = _eval(en.value, env, varargs, depth)
                if v is not None:
                    t[pos] = v
            else:
                key = _eval(en.key, env, varargs, depth)
                v = _eval(en.value, env, varargs, depth)
                if v is not None:
                    t[key] = v
        return t
    if k == "call":
        vals = _eval_call(e, env, varargs, depth)
        return vals[0] if vals else None
    if k == "function":
        return ("__fn__", e, dict(env))
    raise Fail(f"unsupported expr {k}")


def _eval_call(e, env, varargs, depth):
    f = e.func
    args = _eval_exprlist(e.args, env, varargs, depth)
    if f.kind == "var" and f.name in env and isinstance(env[f.name], tuple) and env[f.name] and env[f.name][0] == "__fn__":
        _tag, fnnode, _cap = env[f.name]
        return eval_function(fnnode, args, depth + 1)
    raise Fail("unsupported call")
