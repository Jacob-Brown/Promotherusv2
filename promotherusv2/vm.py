"""Devirtualize Prometheus Vmify output.

Finds the generated VM (runtime function + rebuild(...) data shards),
decodes the shuffled prototype graph, classifies the 52 dispatch handlers
semantically, and lifts each prototype back to a Lua function by
symbolically executing its instruction stream with structured matching
(if/while/repeat/for/and-or/if-expr patterns mirror the VM compiler).
"""
import sys

from .nodes import Node, N, clone, walk_all, transform
from .scope import analyze

BINOP_OF = {"ADD": "+", "SUB": "-", "MUL": "*", "DIV": "/", "MOD": "%",
            "POW": "^", "CONCAT": "..", "LT": "<", "LE": "<=", "GT": ">",
            "GE": ">=", "EQ": "==", "NE": "~="}
UNOP_OF = {"NOT": "not", "NEG": "-", "LEN": "#"}
ALL_OPS = ["LOAD", "NIL", "MOVE", "CLEAR", "CELL", "GETCELL", "SETCELL",
           "GETUP", "SETUP", "GLOBAL", "SETGLOBAL", "GETTABLE", "SETTABLE",
           "TABLE", "EXPAND", "ARGS", "TAKE", "VARARG", "CALL", "RETURN",
           "TAILCALL", "CLOSURE", "JMP", "JFALSE", "JTRUE",
           "ADD", "SUB", "MUL", "DIV", "MOD", "POW", "CONCAT",
           "LT", "LE", "GT", "GE", "EQ", "NE", "NOT", "NEG", "LEN",
           "FORPREP", "FORCHECK", "CLEARS",
           "CALL0", "CALL1", "CALL2", "CALL3",
           "TAILCALL0", "TAILCALL1", "TAILCALL2", "TAILCALL3",
           "RETURN0", "RETURN1", "RETURN2", "RETURN3"]
CLEARLIKE = ("NILCLEAR", "CLEARS")
CALLFAM = ("CALL", "CALL0", "CALL1", "CALL2", "CALL3")


class Fail(Exception):
    pass


def _num(x):
    return N("number", value=float(x))


def _vb(node):
    """Binding id of a var node, or None."""
    if node is None or node.kind != "var":
        return None
    b = getattr(node, "_binding", None)
    return b.id if b is not None else None


def _is_index(e, base_b=None):
    if e is None or e.kind != "index":
        return False
    return base_b is None or _vb(e.base) == base_b


def _idx_reg(e, R_b):
    """If e is R[regvar] return binding of regvar; if R[number] return int."""
    if e.kind != "index" or _vb(e.base) != R_b:
        return None
    if e.index.kind == "var":
        return _vb(e.index)
    if e.index.kind == "number":
        return int(e.index.value)
    return None


def _negnum(e):
    """Negative numeric literal value (number node or unop -number), else None."""
    if e is None:
        return None
    if e.kind == "number" and e.value < 0:
        return e.value
    if e.kind == "unop" and e.op == "-" and e.expr.kind == "number":
        return -e.expr.value
    return None


def _eval_lit(node):
    k = node.kind
    if k == "number":
        return float(node.value)
    if k == "string":
        return node.value
    if k == "bool":
        return bool(node.value)
    if k == "nil":
        return None
    if k == "table":
        d = {}
        lst = []
        has_key = False
        pos = 0
        for e in node.entries:
            v = _eval_lit(e.value)
            if e.key is None:
                pos += 1
                lst.append(v)
                d[pos] = v
            else:
                has_key = True
                d[_eval_lit(e.key)] = v
        return d if has_key else lst
    raise Fail(f"non-literal in VM data: {k}")


def _tolist(v):
    if isinstance(v, dict):
        keys = list(v.keys())
        if keys and all(isinstance(k, (int, float)) and not isinstance(k, bool)
                        for k in keys):
            ikeys = sorted(int(k) for k in keys)
            if ikeys == list(range(1, len(keys) + 1)):
                return [_tolist(v[k]) for k in ikeys]
        return {(_intkey(k)): _tolist(x) for k, x in v.items()}
    if isinstance(v, list):
        return [_tolist(x) for x in v]
    return v


def _intkey(k):
    if isinstance(k, float) and k == int(k):
        return int(k)
    return k


def _intify(v):
    if isinstance(v, list):
        return [_intify(x) for x in v]
    if isinstance(v, float) and v == int(v) and abs(v) < 2 ** 53:
        return int(v)
    return v


class Proto:
    __slots__ = ("code", "constants", "children", "captures", "params", "vararg")


class VMInfo:
    pass


def _find_loop_fn(rt_fn):
    """Locate loop(localfunc with 5 params and a while-true dispatch)."""
    for s in rt_fn.body.stmts:
        fn_node = None
        if s.kind == "localfunc":
            fn_node = s
        elif s.kind == "assign" and s.exprs and s.exprs[0].kind == "function":
            fn_node = s.exprs[0]
        if fn_node is None or len(fn_node.params) != 5:
            continue
        for st in fn_node.body.stmts:
            if st.kind == "while" and st.cond.kind == "bool" and st.cond.value:
                return fn_node, st
    return None, None


def _classify_handlers(disp, C):
    """Walk dispatch if-tree; collect {id: body stmts} leaves."""
    leaves = {}

    def walk_block(blk):
        if blk is None:
            return
        for s in blk.stmts:
            walk_stmt(s)

    def walk_stmt(s):
        if s.kind != "if":
            return
        c = s.cond
        if c.kind == "binop" and c.op == "==" and _vb(c.left) == C["opcode_b"] \
                and c.right.kind == "number":
            leaves[int(c.right.value)] = s.body.stmts
            return
        walk_block(s.body)
        for el in s.elseifs:
            walk_stmt(N("if", cond=el.cond, body=el.body, elseifs=[],
                        elsebody=None))
        walk_block(s.elsebody)

    walk_stmt(disp)
    return leaves


def _find_start_fn(rt_fn, loop_fn):
    accepts = getattr(loop_fn, "_bindings", None)
    # loop as localfunc stmt: binding is in its _bindings; as assign-fn: param binds
    loop_b = None
    for s in rt_fn.body.stmts:
        if s.kind == "localfunc" and s.body is loop_fn.body:
            b = getattr(s, "_bindings", []) or []
            if b:
                loop_b = b[0].id
            break
    for s in rt_fn.body.stmts:
        if s.kind != "localfunc" or s.body is loop_fn.body:
            continue
        if len(s.params) < 3:
            continue
        for st in s.body.stmts:
            if st.kind == "return" and st.exprs and st.exprs[0].kind == "call" \
                    and _vb(st.exprs[0].func) == loop_b:
                return s
    return None


def _try_runtime(call):
    """call: the outer runtime invocation. Returns VMInfo or None."""
    fn = call.func
    if fn.kind != "function" or not call.args:
        return None
    arg0 = call.args[0]
    if arg0.kind != "call" or arg0.func.kind != "var" or len(arg0.args) != 3:
        return None
    if arg0.args[0].kind != "table" or arg0.args[1].kind != "number" \
            or arg0.args[2].kind != "number":
        return None
    loop_fn, wh = _find_loop_fn(fn)
    if loop_fn is None:
        return None
    try:
        vm = VMInfo()
        pbinds = getattr(loop_fn, "_param_bindings", None) or []
        if len(pbinds) != 5:
            return None
        PB, UB, EnvB, RB, VB = [b.id for b in pbinds]
        wb = wh.body.stmts
        if len(wb) < 5:
            return None
        s0 = wb[0]
        if s0.kind != "assign" or len(s0.exprs) != 1 or s0.exprs[0].kind != "index":
            return None
        code_b = _vb(s0.exprs[0].base)
        pc_b = _vb(s0.exprs[0].index)
        i_b = _vb(s0.targets[0])
        if code_b is None or pc_b is None or i_b is None:
            return None
        vm.PB, vm.UB, vm.EnvB, vm.RB, vm.VB = PB, UB, EnvB, RB, VB
        vm.code_b, vm.pc_b, vm.i_b = code_b, pc_b, i_b
        # opcode fetch
        s2 = wb[2]
        if s2.kind != "assign" or len(s2.targets) != 1 \
                or s2.exprs[0].kind != "index" or _vb(s2.exprs[0].base) != i_b \
                or s2.exprs[0].index.kind != "number" \
                or int(s2.exprs[0].index.value) != 1:
            return None
        vm.opcode_b = _vb(s2.targets[0])
        # operand fetch
        s3 = wb[3]
        if s3.kind != "assign" or len(s3.targets) != 4 or len(s3.exprs) != 4:
            return None
        slots = []
        op_vars = []
        for t, e in zip(s3.targets, s3.exprs):
            if e.kind != "index" or _vb(e.base) != i_b or e.index.kind != "number":
                return None
            slots.append(int(e.index.value))
            op_vars.append(_vb(t))
        vm.slots = slots  # [slot_a, slot_b, slot_c, slot_d]
        vm.a_b, vm.b_b, vm.c_b, vm.d_b = op_vars
        # code/constants keys from loop decl
        C = {"P_b": PB, "U_b": UB, "Env_b": EnvB, "R_b": RB, "V_b": VB,
             "code_b": code_b, "pc_b": pc_b, "opcode_b": vm.opcode_b,
             "a_b": vm.a_b, "b_b": vm.b_b, "c_b": vm.c_b, "d_b": vm.d_b}
        code_key = const_key = k_b = None
        for st in loop_fn.body.stmts:
            if st.kind == "while":
                break
            if st.kind == "localdecl":
                binds = getattr(st, "_bindings", []) or []
                for bnd, e in zip(binds, st.exprs):
                    if bnd.id == code_b and e.kind == "index" \
                            and _vb(e.base) == PB and e.index.kind == "number":
                        code_key = int(e.index.value)
                    elif e.kind == "index" and _vb(e.base) == PB \
                            and e.index.kind == "number" and len(binds) == 2:
                        k_b = bnd.id
                        const_key = int(e.index.value)
        if code_key is None or const_key is None:
            return None
        C["K_b"] = k_b
        vm.code_key, vm.const_key = code_key, const_key
        disp = wb[4]
        if disp.kind != "if":
            return None
        leaves = _classify_handlers(disp, C)
        if len(leaves) < 40:
            return None
        vm.leaves = leaves
        vm.C = C
        # count key: negative numeric index anywhere in dispatch
        neg = set()
        for n in walk_all(disp):
            if n.kind == "index" and _negnum(n.index) is not None:
                neg.add(int(_negnum(n.index)))
        vm.count_key = neg.pop() if len(neg) == 1 else None
        # handlers
        id2op, extra = _classify_all(leaves, C, vm)
        vm.id2op = id2op
        vm.children_key = extra.get("children_key")
        vm.captures_key = extra.get("captures_key")
        # start fn params/vararg keys
        vm.params_key = vm.vararg_key = None
        start_fn = _find_start_fn(fn, loop_fn)
        if start_fn is not None:
            sb = getattr(start_fn, "_param_bindings", []) or []
            if sb:
                spb = sb[0].id
                for st in start_fn.body.stmts:
                    if st.kind == "localdecl":
                        for e in st.exprs:
                            if e.kind == "index" and _vb(e.base) == spb \
                                    and e.index.kind == "number" \
                                    and vm.params_key is None:
                                vm.params_key = int(e.index.value)
                                break
                vk = set()
                for st in start_fn.body.stmts:
                    if st.kind == "if":
                        for n in walk_all(st.cond):
                            if n.kind == "index" and _vb(n.base) == spb \
                                    and n.index.kind == "number" \
                                    and int(n.index.value) != vm.params_key:
                                vk.add(int(n.index.value))
                if len(vk) == 1:
                    vm.vararg_key = vk.pop()
        # data
        shards = _eval_lit(arg0.args[0])
        count = int(arg0.args[1].value)
        root_id = int(arg0.args[2].value)
        tables = {i: {} for i in range(1, count + 1)}
        for shard in shards:
            for rec in shard:
                v = rec[2]
                if len(rec) > 3 and rec[3]:
                    v = tables[int(v)]
                tables[int(rec[0])][_intkey(rec[1])] = v
        root = _tolist(tables[root_id])
        if not isinstance(root, list) or not root or not isinstance(root[0], dict):
            return None
        root_dict = root[0]
        vm.root_dict = root_dict
        _resolve_keys(vm, root_dict)
        vm.proto_memo = {}
        vm.root_proto = _decode_proto(vm, root_dict)
        return vm
    except Fail:
        return None


def _resolve_keys(vm, root_dict):
    """Fill children/captures/params/vararg/maxreg keys (extraction + fallback)."""
    known = {vm.code_key, vm.const_key}
    for attr in ("children_key", "captures_key", "params_key", "vararg_key"):
        v = getattr(vm, attr)
        if v is not None:
            known.add(v)
    all_keys = set(root_dict.keys())
    # structural fallback using root dict shapes
    def listof(v, pred):
        return isinstance(v, list) and len(v) > 0 and all(pred(x) for x in v)
    for k in all_keys - known:
        v = root_dict.get(k)
        if vm.children_key is None and listof(v, lambda x: isinstance(x, dict)):
            vm.children_key = k
        elif vm.captures_key is None and listof(
                v, lambda x: isinstance(x, list) and len(x) == 2
                and x[0] in (0, 1) and isinstance(x[1], (int, float))):
            vm.captures_key = k
        elif vm.params_key is None and listof(
                v, lambda x: isinstance(x, list) and len(x) == 2
                and isinstance(x[1], bool)):
            vm.params_key = k
        elif vm.vararg_key is None and isinstance(v, bool):
            vm.vararg_key = k
    rest = all_keys - {vm.code_key, vm.const_key, vm.children_key,
                       vm.captures_key, vm.params_key, vm.vararg_key}
    rest.discard(None)
    if len(rest) == 1:
        vm.maxreg_key = rest.pop()
    else:
        vm.maxreg_key = None
    for attr in ("children_key", "captures_key", "params_key", "vararg_key"):
        if getattr(vm, attr) is None:
            raise Fail(f"missing proto key {attr}")


def _decode_proto(vm, d):
    memo = vm.proto_memo
    key = id(d)
    if key in memo:
        return memo[key]
    p = Proto()
    memo[key] = p
    raw_code = d[vm.code_key]
    code = []
    sa, sb, sc, sd = vm.slots
    for ins in raw_code:
        if isinstance(ins, dict):
            mx = max(ins.keys())
            ins = [ins.get(i) for i in range(1, mx + 1)]
        op = vm.id2op[_intify(ins[0])]
        def at(slot):
            return _intify(ins[slot - 1]) if len(ins) >= slot else None
        oa, ob, oc, od = at(sa), at(sb), at(sc), at(sd)
        if op == "JMP" and oa is not None:
            oa -= 1
        elif op in ("JFALSE", "JTRUE") and ob is not None:
            ob -= 1
        code.append((op, oa, ob, oc, od))
    p.code = code
    p.constants = list(d[vm.const_key])
    p.children = [_decode_proto(vm, c) for c in d[vm.children_key]]
    p.captures = [(int(x[0]), int(x[1])) for x in d[vm.captures_key]]
    p.params = [(int(x[0]), bool(x[1])) for x in d[vm.params_key]]
    p.vararg = bool(d[vm.vararg_key])
    return p


def _find_vm(root):
    for node in walk_all(root):
        if node.kind != "return" or not node.exprs:
            continue
        e = node.exprs[0]
        if e.kind != "call" or e.func.kind != "function":
            continue
        vm = _try_runtime(e)
        if vm is not None:
            return node, e, vm
    return None


# ---------------- handler classification ----------------

def _assign_parts(s):
    if s.kind != "assign" or len(s.targets) != len(s.exprs):
        return None
    return s.targets, s.exprs


def _classify_leaf(stmts, C, vm, extra):
    PB, UB, EnvB, RB, VB = C["P_b"], C["U_b"], C["Env_b"], C["R_b"], C["V_b"]
    KB, pc_b = C["K_b"], C["pc_b"]
    a_b, b_b, c_b, d_b = C["a_b"], C["b_b"], C["c_b"], C["d_b"]

    def Ridx(e, reg_b):
        return e.kind == "index" and _vb(e.base) == RB and _vb(e.index) == reg_b

    def Rany(e):
        return e.kind == "index" and _vb(e.base) == RB

    def is_call(e):
        return e.kind == "call"

    if not stmts:
        return "RETURN0"
    # single return
    if len(stmts) == 1 and stmts[0].kind == "return":
        exprs = stmts[0].exprs
        if exprs and all(Rany(e) for e in exprs):
            return f"RETURN{len(exprs)}"
        if not exprs:
            return "RETURN0"
        return None
    body_nodes = []
    for s in stmts:
        body_nodes.extend(walk_all(s))
    # FORCHECK: if with R[d] ~= R[d]
    for s in stmts:
        if s.kind == "if" and s.cond.kind == "binop" and s.cond.op == "~=" \
                and Ridx(s.cond.left, d_b) and Ridx(s.cond.right, d_b):
            return "FORCHECK"
    # FORPREP: 'for' error strings (or hoisted-string structural pattern)
    for n in body_nodes:
        if n.kind == "string" and n.value.startswith(b"'for'"):
            return "FORPREP"
    if len(stmts) >= 9:
        ok = True
        ii = 0
        for reg_b in (a_b, b_b, c_b):
            s0 = stmts[ii]
            if s0.kind != "assign" or len(s0.targets) != 1 \
                    or s0.exprs[0].kind != "call" or not s0.exprs[0].args \
                    or not Ridx(s0.exprs[0].args[0], reg_b):
                ok = False
                break
            tmp = _vb(s0.targets[0])
            ii += 1
            if ii >= len(stmts) or stmts[ii].kind != "if" \
                    or stmts[ii].cond.kind != "binop" \
                    or stmts[ii].cond.op != "==" \
                    or _vb(stmts[ii].cond.left) != tmp \
                    or stmts[ii].cond.right.kind != "nil":
                ok = False
                break
            ii += 1
            if ii >= len(stmts) or stmts[ii].kind != "assign" \
                    or not Ridx(stmts[ii].targets[0], reg_b) \
                    or _vb(stmts[ii].exprs[0]) != tmp:
                ok = False
                break
            ii += 1
        if ok:
            return "FORPREP"
    # ARGS: contains generic for
    for s in stmts:
        if s.kind == "forin":
            return "ARGS"
    # EXPAND / CLEARS: contains numeric for
    for s in stmts:
        if s.kind == "fornum":
            lim = s.limit
            if lim.kind == "unop" and lim.op == "#" and _vb(lim.expr) == a_b:
                return "CLEARS"
            if lim.kind == "index" and _negnum(lim.index) is not None:
                return "EXPAND"
    # JMP
    if len(stmts) == 1 and stmts[0].kind == "assign":
        t, e = stmts[0].targets[0], stmts[0].exprs[0]
        if _vb(t) == pc_b and _vb(e) == a_b:
            return "JMP"
    # CELL: x = R[b]; R[a] = {x}
    if len(stmts) == 2 and stmts[0].kind == "assign" and stmts[1].kind == "assign":
        t1, e1 = stmts[0].targets[0], stmts[0].exprs[0]
        t2, e2 = stmts[1].targets[0], stmts[1].exprs[0]
        if Ridx(e1, b_b) and t1.kind == "var" and Ridx(t2, a_b) \
                and e2.kind == "table" and len(e2.entries) == 1 \
                and e2.entries[0].key is None and _vb(e2.entries[0].value) == _vb(t1):
            return "CELL"
        # JFALSE / JTRUE: x = R[a]; R[a] = nil; if (not) x then pc = b end
        if Ridx(e1, a_b) and Ridx(t2, a_b) and e2.kind == "nil":
            pass  # handled below (len==3)
    if len(stmts) == 3 and stmts[2].kind == "if":
        s0, s1, s2 = stmts
        if s0.kind == "assign" and s1.kind == "assign":
            t1, e1 = s0.targets[0], s0.exprs[0]
            t2, e2 = s1.targets[0], s1.exprs[0]
            cond = s2.cond
            is_not = cond.kind == "unop" and cond.op == "not" and _vb(cond.expr) == _vb(t1)
            is_var = _vb(cond) == _vb(t1)
            inner = s2.body.stmts
            if (is_not or is_var) and Ridx(e1, a_b) and Ridx(t2, a_b) \
                    and e2.kind == "nil" and len(inner) == 1 \
                    and inner[0].kind == "assign" \
                    and _vb(inner[0].targets[0]) == pc_b \
                    and _vb(inner[0].exprs[0]) == b_b:
                return "JFALSE" if is_not else "JTRUE"
    # helpers to find call-family signatures
    def find_countkey_table():
        for n in body_nodes:
            if n.kind == "table":
                has_neg = any(ent.key is not None and _negnum(ent.key) is not None
                              for ent in n.entries)
                has_env = any(ent.key is None and _vb(ent.value) == EnvB
                              for ent in n.entries)
                if has_neg and has_env:
                    return True
        return False

    def first_assign():
        s = stmts[0]
        if s.kind == "assign":
            return s
        return None

    # RETURN (packed): x = R[a]; return unpack(x, 1, x[count])
    fa = first_assign()
    if fa is not None and len(fa.targets) == 1 and len(stmts) >= 2 \
            and stmts[1].kind == "return" and stmts[1].exprs \
            and is_call(stmts[1].exprs[0]):
        call = stmts[1].exprs[0]
        if call.args and call.args[-1].kind == "index" \
                and _negnum(call.args[-1].index) is not None:
            return "RETURN"
    # TAILCALL family: top-level return of a call (not packed-return above)
    for s in stmts:
        if s.kind == "return" and s.exprs and is_call(s.exprs[0]):
            call = s.exprs[0]
            if fa is not None and len(fa.targets) == 2:
                return "TAILCALL"
            # fixed: args are R[b[i]] reads
            if call.args and all(
                    a.kind == "index" and _vb(a.base) == RB
                    and a.index.kind == "index" and _vb(a.index.base) == b_b
                    for a in call.args):
                return f"TAILCALL{len(call.args)}"
            if not call.args:
                return "TAILCALL0"
            return "TAILCALL"
    # CALL family: countkey table present
    if find_countkey_table():
        if fa is not None and len(fa.targets) == 2:
            return "CALL"
        # fixed arity: invocation x(R[c[1]], ...) with func == first target var
        if fa is not None and len(fa.targets) == 1:
            xb = _vb(fa.targets[0])
            for n in body_nodes:
                if n.kind == "call" and _vb(n.func) == xb:
                    args = n.args
                    if args and all(
                            a.kind == "index" and _vb(a.base) == RB
                            and a.index.kind == "index" and _vb(a.index.base) == c_b
                            for a in args):
                        return f"CALL{len(args)}"
                    if not args:
                        return "CALL0"
            return "CALL0"
        return "CALL"
    # CLOSURE: x = P[children][b]
    for s in stmts:
        if s.kind == "assign":
            for t, e in zip(s.targets, s.exprs):
                if e.kind == "index" and _vb(e.index) == b_b \
                        and e.base.kind == "index" and _vb(e.base.base) == PB \
                        and e.base.index.kind == "number":
                    extra["children_key"] = int(e.base.index.value)
                    # captures key: index(t_var, KEY)[...] or #t_var[KEY]
                    tb = _vb(t)
                    for n in body_nodes:
                        if n.kind == "index" and _vb(n.base) == tb \
                                and n.index.kind == "number" \
                                and int(n.index.value) != extra["children_key"] \
                                and n.index.value > 0:
                            extra["captures_key"] = int(n.index.value)
                            break
                    return "CLOSURE"
    # single-assign bodies
    if len(stmts) == 1 and stmts[0].kind == "assign":
        s = stmts[0]
        if len(s.targets) != 1:
            return None
        t, e = s.targets[0], s.exprs[0]
        # SETTABLE: R[a][R[b]] = R[c]
        if t.kind == "index" and Ridx(t.base, a_b) and Ridx(t.index, b_b) \
                and Ridx(e, c_b):
            return "SETTABLE"
        # SETCELL: R[a][1] = R[b]
        if t.kind == "index" and Ridx(t.base, a_b) and t.index.kind == "number" \
                and t.index.value == 1 and Ridx(e, b_b):
            return "SETCELL"
        # SETUP: U[a][1] = R[b]
        if t.kind == "index" and t.base.kind == "index" and _vb(t.base.base) == UB \
                and _vb(t.base.index) == a_b and t.index.kind == "number" \
                and t.index.value == 1 and Ridx(e, b_b):
            return "SETUP"
        # SETGLOBAL: Env[K[a]] = R[b]
        if t.kind == "index" and _vb(t.base) == EnvB and t.index.kind == "index" \
                and _vb(t.index.base) == KB and _vb(t.index.index) == a_b \
                and Ridx(e, b_b):
            return "SETGLOBAL"
        if Ridx(t, a_b):
            if e.kind == "nil":
                return "NILCLEAR"
            if e.kind == "table" and not e.entries:
                return "TABLE"
            if _vb(e) == VB:
                return "VARARG"
            if e.kind == "index" and _vb(e.base) == RB and _vb(e.index) == b_b:
                return "MOVE"
            if e.kind == "index" and _vb(e.base) == KB and _vb(e.index) == b_b:
                return "LOAD"
            if e.kind == "index" and _vb(e.base) == EnvB \
                    and e.index.kind == "index" and _vb(e.index.base) == KB \
                    and _vb(e.index.index) == b_b:
                return "GLOBAL"
            if e.kind == "index" and e.base.kind == "index" \
                    and _vb(e.base.base) == UB and _vb(e.base.index) == b_b \
                    and e.index.kind == "number" and e.index.value == 1:
                return "GETUP"
            if e.kind == "index" and Ridx(e.base, b_b):
                if e.index.kind == "number" and e.index.value == 1:
                    return "GETCELL"
                if Ridx(e.index, c_b):
                    return "GETTABLE"
                if _vb(e.index) == c_b:
                    return "TAKE"
                return None
            if e.kind == "unop":
                for name, op in UNOP_OF.items():
                    if e.op == op and Ridx(e.expr, b_b):
                        return name
                return None
            if e.kind == "binop":
                for name, op in BINOP_OF.items():
                    if e.op == op and Ridx(e.left, b_b) and Ridx(e.right, c_b):
                        return name
                return None
            return None
    return None


def _classify_all(leaves, C, vm):
    id2op = {}
    extra = {}
    for oid, stmts in leaves.items():
        op = _classify_leaf(stmts, C, vm, extra)
        if op is None:
            raise Fail(f"unclassified handler id={oid}")
        id2op[oid] = op
    names = set(id2op.values())
    required = set(ALL_OPS) - {"NIL", "CLEAR"}
    missing = required - names
    if missing:
        raise Fail(f"missing handlers: {sorted(missing)}")
    if "NILCLEAR" not in names:
        raise Fail("no NILCLEAR handler")
    return id2op, extra


# ---------------- lifter ----------------

def _nilnode():
    return N("nil")


def _varnode(name):
    return N("var", name=name)


def _impure(node):
    if node is None:
        return False
    k = node.kind
    if k in ("call", "methodcall", "vmtake"):
        return True
    for ch in node.__dict__.values():
        if isinstance(ch, Node) and _impure(ch):
            return True
        if isinstance(ch, list):
            for c in ch:
                if isinstance(c, Node) and _impure(c):
                    return True
    return False


def _skey(node):
    """Structural key string for a (vmtake-free) expr node."""
    if node is None:
        return "nil"
    k = node.kind
    if k == "var":
        return f"v:{node.name}"
    if k == "number":
        return f"n:{node.value!r}"
    if k == "string":
        return f"s:{node.value!r}"
    if k == "bool":
        return f"b:{node.value}"
    if k == "nil":
        return "z"
    if k == "vararg":
        return "..."
    if k == "index":
        return f"[{_skey(node.base)}|{_skey(node.index)}]"
    if k == "call":
        return f"call({_skey(node.func)}|{','.join(_skey(x) for x in node.args)})"
    if k == "methodcall":
        return f"mcall({_skey(node.base)}|{node.name}|{','.join(_skey(x) for x in node.args)})"
    if k == "binop":
        return f"({_skey(node.left)}{node.op}{_skey(node.right)})"
    if k == "unop":
        return f"{node.op}({_skey(node.expr)})"
    if k == "table":
        return "{" + ",".join(
            f"{_skey(e.key)}={_skey(e.value)}" for e in node.entries) + "}"
    if k == "function":
        return "fn?"
    return k + "?"


class _S:
    __slots__ = ("out", "env", "bpc", "last_stmt_end", "expr_only",
                 "break_pc", "cont_pc", "end", "cur_pc")


class Lifter:
    def __init__(self, vm, proto, upvalue_names):
        self.vm = vm
        self.proto = proto
        self.code = proto.code
        self.consts = proto.constants
        self.upvalue_names = upvalue_names
        self.locals = {}          # reg -> [name, boxed]
        self.all_locals = []      # declared (non-param) local names, in order
        self.param_names = []
        self.counter = 0
        self.temp_cache = {}      # vmtake source key -> temp var name
        self.param_env = {}
        for i, (reg, boxed) in enumerate(proto.params):
            nm = f"arg{i + 1}"
            self.locals[reg] = [nm, boxed]
            self.param_names.append(nm)
            self.param_env[reg] = _varnode(nm)

    # -- names / locals --
    def new_name(self):
        self.counter += 1
        return f"_v{self.counter}"

    def register_local(self, reg, boxed=False):
        cur = self.locals.get(reg)
        if cur is not None:
            cur[1] = cur[1] or boxed
            return cur[0]
        nm = self.new_name()
        self.locals[reg] = [nm, boxed]
        self.all_locals.append(nm)
        return nm

    def varnode(self, reg):
        return _varnode(self.locals[reg][0])

    def snap_locals(self):
        return {k: list(v) for k, v in self.locals.items()}

    def restore_locals(self, snap):
        self.locals = {k: list(v) for k, v in snap.items()}

    # -- env --
    @staticmethod
    def snap_env(env):
        out = {}
        for k, v in env.items():
            if isinstance(v, tuple) and v and v[0] == "table":
                out[k] = ("table", list(v[1]))
            else:
                out[k] = v
        return out

    def scalar(self, v):
        """Env value -> expression node (may embed vmtake)."""
        if v is None:
            return _nilnode()
        if isinstance(v, Node):
            return clone(v)
        tag = v[0]
        if tag == "vararg":
            return N("vararg")
        if tag == "callpack":
            return clone(v[1])
        if tag == "table":
            return N("table", entries=[clone(e) for e in v[1]])
        if tag == "take":
            src, idx = v[1], v[2]
            if src == ("vararg",):
                if idx == 1:
                    return N("vararg")
                return N("vmtake", src="v", index=idx, srcnode=None)
            return N("vmtake", src="c", index=idx, srcnode=src[1])
        raise Fail(f"scalarize {tag}")

    def unpack_args(self, v):
        """Env value -> arg expr list for a call/return (multi-value aware)."""
        if v is None:
            raise Fail("unpack dead tuple")
        if isinstance(v, Node):
            return [clone(v)]
        tag = v[0]
        if tag == "vararg":
            return [N("vararg")]
        if tag == "callpack":
            return [clone(v[1])]
        if tag == "args":
            out = [clone(x) for x in v[1]]
            tail = v[2]
            if tail is None:
                pass
            elif tail == ("vararg",):
                out.append(N("vararg"))
            elif isinstance(tail, Node):
                out.append(clone(tail))
            return out
        raise Fail(f"unpack {tag}")

    # -- statement emission with vmtake materialization --
    def _materialize(self, out, stmt):
        decls = []
        cache = self.temp_cache

        def repl(n):
            if n.kind != "vmtake":
                return None
            if n.src == "v":
                key = ("v",)
            else:
                key = ("c", _skey(n.srcnode))
            tvar = cache.get(key)
            if tvar is None:
                tvar = self.new_name()
                cache[key] = tvar
                if n.src == "v":
                    expr = N("table", entries=[N("entry", key=None,
                                                  value=N("vararg"))])
                else:
                    expr = N("table", entries=[N("entry", key=None,
                                                  value=clone(n.srcnode))])
                expr = fix(expr)
                decls.append(N("localdecl", names=[tvar], exprs=[expr]))
            return N("index", base=_varnode(tvar), index=_num(n.index))

        def fix(node):
            return transform(node, repl)

        stmt = fix(stmt)
        out.extend(decls)
        return stmt

    def emit(self, S, stmt):
        if S.expr_only:
            raise Fail("statement in expr region")
        stmt = self._materialize(S.out, stmt)
        S.out.append(stmt)
        S.last_stmt_end = S.cur_pc + 1
        self._record(S, S.cur_pc + 1)

    def _record(self, S, pc):
        if pc not in S.bpc:
            S.bpc[pc] = (len(S.out), self.snap_env(S.env), self.snap_locals())

    def finish_stmt(self, S, stmt):
        self.emit(S, stmt)

    # -- call building --
    def build_call(self, fn_tree, arg_trees):
        """Returns call node, or the string 'ENV' for getfenv intercept."""
        if fn_tree.kind == "var" and fn_tree.name == "getfenv" \
                and getattr(fn_tree, "_binding", None) is None:
            if not arg_trees:
                return "ENV"
            a0 = arg_trees[0]
            if len(arg_trees) == 1 and (
                    (a0.kind == "number" and a0.value == 1.0)
                    or a0.kind == "nil"):
                return "ENV"
        return N("call", func=fn_tree, args=arg_trees)

    # -- range scanning --
    def scan_range(self, start, end, env, expr_only=False,
                   break_pc=None, cont_pc=None):
        S = _S()
        S.out = []
        S.env = env
        S.bpc = {}
        S.last_stmt_end = start
        S.expr_only = expr_only
        S.break_pc = break_pc
        S.cont_pc = cont_pc
        S.end = end
        S.cur_pc = start
        self._record(S, start)
        pc = start
        code = self.code
        while pc < end:
            S.cur_pc = pc
            self._record(S, pc)
            op = code[pc][0]
            if op == "FORPREP":
                npc = self._numfor(S, pc)
            elif op in CALLFAM:
                npc = self._try_generic(S, pc)
                if npc is None:
                    self._instr(S, pc)
                    npc = pc + 1
            elif op in ("JFALSE", "JTRUE"):
                npc = self._jump(S, pc)
            elif op == "JMP":
                npc = self._jmp(S, pc)
            else:
                self._instr(S, pc)
                npc = pc + 1
                if op in CLEARLIKE and S.last_stmt_end == pc:
                    S.last_stmt_end = pc + 1
            if npc != pc + 1:
                S.last_stmt_end = npc
                self._record(S, npc)
            pc = npc
        return S.out, S.env

    def _skip_clear_fwd(self, pc, end):
        code = self.code
        while pc < end and code[pc][0] in CLEARLIKE:
            pc += 1
        return pc

    def _skip_clear_bwd(self, pc, lo):
        code = self.code
        while pc >= lo and code[pc][0] in CLEARLIKE:
            pc -= 1
        return pc

    def _numfor(self, S, pc):
        code = self.code
        _, ci, cl, cs = code[pc][0], code[pc][1], code[pc][2], code[pc][3]
        env = S.env
        q = self._skip_clear_fwd(pc + 1, S.end)
        if q >= S.end or code[q][0] != "FORCHECK":
            raise Fail("numeric for: no FORCHECK")
        _, ok, b2, c2, d2 = code[q]
        if (b2, c2, d2) != (ci, cl, cs):
            raise Fail("numeric for: FORCHECK regs mismatch")
        q += 1
        if q >= S.end or code[q][0] != "JFALSE" or code[q][1] != ok:
            raise Fail("numeric for: no JFALSE")
        T = code[q][2]
        q += 1
        if S.expr_only:
            raise Fail("numeric for in expr region")
        if q >= S.end or code[q][0] not in ("MOVE", "CELL") or code[q][2] != ci:
            raise Fail("numeric for: no loop-var init")
        var_reg = code[q][1]
        boxed = code[q][0] == "CELL"
        if T - 1 >= q and code[T - 1][0] == "JMP" and code[T - 1][1] == pc + 1:
            pass
        else:
            raise Fail("numeric for: no back edge")
        # advance block just before JMP at T-1: [ADD t,ci,cs; MOVE ci,t]
        # or optimizer-retargeted [ADD ci,ci,cs]
        r = self._skip_clear_bwd(T - 2, q)
        if r >= q and code[r][0] == "MOVE" and code[r][1] == ci:
            tmp = code[r][2]
            r = self._skip_clear_bwd(r - 1, q)
            if r < q or code[r][0] != "ADD" or code[r][1] != tmp \
                    or code[r][2] != ci or code[r][3] != cs:
                raise Fail("numeric for: no advance ADD")
            add_pos = r
        elif r >= q and code[r][0] == "ADD" and code[r][1] == ci \
                and code[r][2] == ci and code[r][3] == cs:
            add_pos = r
        else:
            raise Fail("numeric for: no advance")
        locals_before = self.snap_locals()
        name = self.register_local(var_reg, boxed)
        envB = self.snap_env(env)
        envB[var_reg] = _varnode(name)
        body_out, _ = self.scan_range(q + 1, add_pos, envB,
                                      break_pc=T, cont_pc=add_pos)
        self.restore_locals(locals_before)
        init_t = self.scalar(env.get(ci))
        limit_t = self.scalar(env.get(cl))
        step_t = self.scalar(env.get(cs))
        stmt = N("fornum", var=name, init=init_t, limit=limit_t, step=step_t,
                 body=N("block", stmts=body_out))
        S.cur_pc = pc
        stmt = self._materialize(S.out, stmt)
        S.out.append(stmt)
        return T

    def _try_generic(self, S, pc):
        code = self.code
        ins = code[pc]
        op = ins[0]
        if ins[4] != -1:
            return None
        res = ins[1]
        fn_reg = ins[2]
        args_spec = ins[3]
        end = S.end
        q = pc + 1
        def expect(p, *ops):
            return p < end and code[p][0] in ops
        if not expect(q, "TAKE") or code[q][2] != res or code[q][3] != 1:
            return None
        first = code[q][1]
        q += 1
        if not expect(q, "NILCLEAR"):
            return None
        nilreg = code[q][1]
        q += 1
        if not expect(q, "EQ"):
            return None
        ended = code[q][1]
        if {code[q][2], code[q][3]} != {first, nilreg}:
            return None
        q += 1
        if not expect(q, "JTRUE") or code[q][1] != ended:
            return None
        T = code[q][2]
        q += 1
        if not expect(q, "MOVE") or code[q][2] != first:
            return None
        control_reg = code[q][1]
        q += 1
        vars_ = []
        while q < end and code[q][0] == "TAKE" and code[q][2] == res:
            take_reg = code[q][1]
            idx = code[q][3]
            q += 1
            if not expect(q, "MOVE", "CELL") or code[q][2] != take_reg:
                return None
            vars_.append((code[q][1], code[q][0] == "CELL", idx))
            q += 1
        if T - 1 < q or code[T - 1][0] != "JMP" or code[T - 1][1] != pc:
            return None
        if S.expr_only:
            raise Fail("generic for in expr region")
        env = S.env
        iter_t = self.scalar(env.get(fn_reg))
        if isinstance(args_spec, list):
            if len(args_spec) != 2:
                return None
            state_t = self.scalar(env.get(args_spec[0]))
            control_t = self.scalar(env.get(args_spec[1]))
        else:
            tup = env.get(args_spec)
            if not (isinstance(tup, tuple) and tup and tup[0] == "args"
                    and len(tup[1]) == 2 and tup[2] is None):
                return None
            state_t = clone(tup[1][0])
            control_t = clone(tup[1][1])
        locals_before = self.snap_locals()
        var_names = []
        envB = self.snap_env(env)
        for (vreg, boxed, _idx) in vars_:
            nm = self.register_local(vreg, boxed)
            var_names.append(nm)
            envB[vreg] = _varnode(nm)
        body_out, _ = self.scan_range(q, T - 1, envB,
                                      break_pc=T, cont_pc=T - 1)
        self.restore_locals(locals_before)
        stmt = N("forin", vars=var_names, exprs=[iter_t, state_t, control_t],
                 body=N("block", stmts=body_out))
        stmt = self._materialize(S.out, stmt)
        S.out.append(stmt)
        return T

    def _jmp(self, S, pc):
        tgt = self.code[pc][1]
        if tgt is not None and S.break_pc is not None and tgt == S.break_pc:
            self.emit(S, N("break"))
            return pc + 1
        if tgt is not None and S.cont_pc is not None and tgt == S.cont_pc:
            self.emit(S, N("continue"))
            return pc + 1
        if tgt is None or tgt >= S.end:
            return pc + 1
        S.out.append(N("vmjump", target=tgt))
        S.last_stmt_end = pc + 1
        self._record(S, pc + 1)
        return pc + 1

    # -- jumps / structured constructs --
    def _jump(self, S, pc):
        code = self.code
        op, a, T = code[pc][0], code[pc][1], code[pc][2]
        r = self._try_andor(S, pc)
        if r is not None:
            return r
        if op == "JFALSE" and not S.expr_only:
            # if-statement: CLEAR cond is first instr of then-branch
            nxt = pc + 1
            if nxt < S.end and code[nxt][0] == "NILCLEAR" and code[nxt][1] == a \
                    and T - 1 > pc and code[T - 1][0] == "JMP":
                return self._do_if(S, pc)
            # while: back edge to cond region start
            if T - 1 > pc and code[T - 1][0] == "JMP" \
                    and code[T - 1][1] == S.last_stmt_end:
                return self._do_while(S, pc)
        r = self._try_ifexpr(S, pc)
        if r is not None:
            return r
        if op == "JTRUE" and not S.expr_only:
            return self._do_repeat(S, pc)
        raise Fail(f"unmatched {op} at {pc}")

    def _try_andor(self, S, pc):
        code = self.code
        op, a, T = code[pc][0], code[pc][1], code[pc][2]
        if pc < 1:
            return None
        prev = code[pc - 1]
        if prev[0] != "MOVE" or prev[2] != a or prev[1] == a:
            return None
        res = prev[1]
        left = S.env.get(res)
        if left is None:
            return None
        left_t = self.scalar(left)
        for q in range(pc + 1, S.end):
            if code[q][0] != "JMP":
                continue
            if code[q - 1][0] != "MOVE" or code[q - 1][1] != res:
                continue
            join = code[q][1]
            if join is None or join <= q or join > S.end or join < T:
                continue
            ok = True
            for r in range(T, join):
                if code[r][0] not in CLEARLIKE:
                    ok = False
                    break
            if not ok:
                continue
            env2 = self.snap_env(S.env)
            try:
                _, env2 = self.scan_range(pc + 1, q, env2, expr_only=True)
            except Fail:
                continue
            if env2.get(res) is None:
                continue
            right_t = self.scalar(env2[res])
            opname = "and" if op == "JFALSE" else "or"
            S.env[res] = N("binop", op=opname, left=left_t, right=right_t)
            S.env[a] = _nilnode()
            return join
        return None

    def _try_ifexpr(self, S, pc):
        code = self.code
        if code[pc][0] != "JFALSE":
            return None
        cond_reg, T = code[pc][1], code[pc][2]
        if T is None or T <= pc or T > S.end:
            return None
        cond_v = S.env.get(cond_reg)
        if cond_v is None:
            return None
        try:
            cond_t = self.scalar(cond_v)
        except Fail:
            return None
        for q in range(pc + 1, min(T, S.end)):
            if code[q][0] != "JMP":
                continue
            if q < 1 or code[q - 1][0] != "MOVE":
                continue
            res = code[q - 1][1]
            join = code[q][1]
            if join is None or join <= T or join > S.end:
                continue
            env2 = self.snap_env(S.env)
            try:
                _, env2 = self.scan_range(pc + 1, q, env2, expr_only=True)
            except Fail:
                continue
            if env2.get(res) is None:
                continue
            val_t = self.scalar(env2[res])
            env3 = self.snap_env(S.env)
            try:
                _, env3 = self.scan_range(T, join, env3, expr_only=True)
            except Fail:
                continue
            if env3.get(res) is None:
                continue
            else_t = self.scalar(env3[res])
            S.env[res] = N("ifexpr", cond=cond_t, then=val_t, elseifs=[],
                           else_=else_t)
            S.env[cond_reg] = _nilnode()
            return join
        return None

    def _do_if(self, S, pc):
        code = self.code
        _, a, T = code[pc][0], code[pc][1], code[pc][2]
        done_pos = code[T - 1][1]
        if done_pos is None or done_pos < T or done_pos > S.end:
            raise Fail("if: bad done target")
        cond_t = self.scalar(S.env.get(a))
        locals_before = self.snap_locals()
        env_t = self.snap_env(S.env)
        then_out, _ = self.scan_range(pc + 1, T - 1, env_t,
                                      break_pc=S.break_pc, cont_pc=S.cont_pc)
        self.restore_locals(locals_before)
        else_out = None
        if done_pos > T:
            env_e = self.snap_env(S.env)
            else_out, _ = self.scan_range(T, done_pos, env_e,
                                          break_pc=S.break_pc,
                                          cont_pc=S.cont_pc)
            self.restore_locals(locals_before)
        node = N("if", cond=cond_t, body=N("block", stmts=then_out),
                 elseifs=[], elsebody=None)
        if else_out is not None:
            node.elsebody = N("block", stmts=else_out)
            # flatten elif chains
            while node.elsebody is not None and len(node.elsebody.stmts) == 1 \
                    and node.elsebody.stmts[0].kind == "if":
                inner = node.elsebody.stmts[0]
                node.elseifs.append(N("elseif", cond=inner.cond,
                                      body=inner.body))
                node.elseifs.extend(inner.elseifs)
                node.elsebody = inner.elsebody
        S.cur_pc = pc
        stmt = self._materialize(S.out, node)
        S.out.append(stmt)
        return done_pos

    def _do_while(self, S, pc):
        code = self.code
        _, a, T = code[pc][0], code[pc][1], code[pc][2]
        cond_t = self.scalar(S.env.get(a))
        locals_before = self.snap_locals()
        env_b = self.snap_env(S.env)
        body_out, _ = self.scan_range(pc + 1, T - 1, env_b,
                                      break_pc=T, cont_pc=T - 1)
        self.restore_locals(locals_before)
        node = N("while", cond=cond_t, body=N("block", stmts=body_out))
        stmt = self._materialize(S.out, node)
        S.out.append(stmt)
        return T

    def _do_repeat(self, S, pc):
        code = self.code
        _, a, T = code[pc][0], code[pc][1], code[pc][2]
        f = self._skip_clear_fwd(pc + 1, S.end)
        if f >= S.end or code[f][0] != "JMP":
            raise Fail("repeat: no fallthrough JMP")
        B = code[f][1]
        bnd = S.bpc.get(B)
        if bnd is None:
            raise Fail("repeat: body start not a boundary")
        outlen, env_snap, locals_snap = bnd
        cond_t = self.scalar(S.env.get(a))
        body_out = S.out[outlen:]
        below = {n.target for s in body_out for n in walk_all(s)
                 if n.kind == "vmjump" and n.target is not None and n.target < pc}
        if len(below) > 1:
            raise Fail("repeat: ambiguous continue targets")
        cond_pos = below.pop() if below else None
        # break range: (fallthrough JMP .. first non-clear after T]
        break_hi = T
        while break_hi < S.end and code[break_hi][0] in CLEARLIKE:
            break_hi += 1

        def rw(node):
            if node.kind != "vmjump":
                return None
            t = node.target
            if t == cond_pos:
                return N("continue")
            if f < t <= break_hi:
                return N("break")
            return node
        body_out = [transform(s, rw) for s in body_out]
        for s in body_out:
            for n in walk_all(s):
                if n.kind == "vmjump":
                    raise Fail("repeat: unresolved jump")
        del S.out[outlen:]
        self.restore_locals(locals_snap)
        S.env.clear()
        S.env.update(self.snap_env(env_snap))
        node = N("repeat", cond=cond_t, body=N("block", stmts=body_out))
        stmt = self._materialize(S.out, node)
        S.out.append(stmt)
        return T

    # -- single instructions --
    def _const_str(self, idx):
        v = self.consts[idx - 1]
        if not isinstance(v, bytes):
            raise Fail("const not string")
        return v.decode("latin-1")

    def _literal(self, v):
        if isinstance(v, bool):
            return N("bool", value=v)
        if isinstance(v, bytes):
            return N("string", value=v)
        if isinstance(v, (int, float)):
            return _num(v)
        if v is None:
            return _nilnode()
        raise Fail(f"bad constant {v!r}")

    def _mat_temp(self, S, tree):
        nm = self.new_name()
        decl = N("localdecl", names=[nm], exprs=[tree])
        self.emit(S, decl)
        return _varnode(nm)

    def _call_instr(self, S, pc):
        op, a, b, c, d = self.code[pc]
        env = S.env
        fn_t = self.scalar(env.get(b))
        if op == "CALL":
            arg_trees = self.unpack_args(env.get(c))
        else:
            arg_trees = [self.scalar(env.get(r)) for r in (c or [])]
        built = self.build_call(fn_t, arg_trees)
        if built == "ENV":
            if d == -1 and a:
                env[a] = ("args", [_varnode("_G")], None)
            elif d == 1 and a:
                env[a] = _varnode("_G")
            return
        if d == -1:
            if a:
                env[a] = ("callpack", built)
        elif d == 1:
            if a:
                env[a] = built
        elif d == 0:
            self.emit(S, N("callstmt", expr=built))
        else:
            raise Fail(f"bad call mode {d}")

    def _tailcall_instr(self, S, pc):
        op, a, b, c, d = self.code[pc]
        env = S.env
        fn_t = self.scalar(env.get(a))
        if op == "TAILCALL":
            arg_trees = self.unpack_args(env.get(b))
        else:
            arg_trees = [self.scalar(env.get(r)) for r in (b or [])]
        built = self.build_call(fn_t, arg_trees)
        expr = _varnode("_G") if built == "ENV" else built
        self.emit(S, N("return", exprs=[expr]))

    def _instr(self, S, pc):
        code = self.code
        op, a, b, c, d = code[pc]
        env = S.env
        if op == "MOVE":
            if a in self.locals:
                if S.expr_only:
                    raise Fail("MOVE to local in expr region")
                val = self.scalar(env.get(b))
                self.emit(S, N("assign", targets=[self.varnode(a)], exprs=[val]))
                env[a] = self.varnode(a)
            elif b in self.locals:
                env[a] = self.varnode(b)
            elif S.expr_only:
                env[a] = self.scalar(env.get(b))
            else:
                nxt = pc + 1
                if nxt < S.end and code[nxt][0] in ("JFALSE", "JTRUE") \
                        and code[nxt][1] == b and a != b:
                    env[a] = self.scalar(env.get(b))
                elif env.get(b) is None:
                    env[a] = None
                else:
                    nm = self.register_local(a, False)
                    val = self.scalar(env.get(b))
                    self.emit(S, N("assign", targets=[_varnode(nm)], exprs=[val]))
                    env[a] = _varnode(nm)
        elif op == "CELL":
            if S.expr_only:
                raise Fail("CELL in expr region")
            nm = self.register_local(a, True)
            val = self.scalar(env.get(b))
            self.emit(S, N("assign", targets=[_varnode(nm)], exprs=[val]))
            env[a] = _varnode(nm)
        elif op == "GETCELL":
            nm = self.register_local(b, True)
            env[a] = _varnode(nm)
        elif op == "SETCELL":
            if S.expr_only:
                raise Fail("SETCELL in expr region")
            nm = self.register_local(a, True)
            val = self.scalar(env.get(b))
            self.emit(S, N("assign", targets=[_varnode(nm)], exprs=[val]))
        elif op == "GETUP":
            if b is None or b >= len(self.upvalue_names):
                raise Fail("GETUP out of range")
            env[a] = _varnode(self.upvalue_names[b])
        elif op == "SETUP":
            if a is None or a >= len(self.upvalue_names):
                raise Fail("SETUP out of range")
            val = self.scalar(env.get(b))
            self.emit(S, N("assign",
                           targets=[_varnode(self.upvalue_names[a])],
                           exprs=[val]))
        elif op == "GLOBAL":
            env[a] = _varnode(self._const_str(b))
        elif op == "SETGLOBAL":
            val = self.scalar(env.get(b))
            self.emit(S, N("assign",
                           targets=[_varnode(self._const_str(a))],
                           exprs=[val]))
        elif op == "LOAD":
            env[a] = self._literal(self.consts[b - 1])
        elif op == "NILCLEAR":
            if a in self.locals:
                del self.locals[a]
            env[a] = _nilnode()
        elif op == "CLEARS":
            for r in (a or []):
                if r in self.locals:
                    del self.locals[r]
                env[r] = _nilnode()
        elif op == "TABLE":
            env[a] = ("table", [])
        elif op == "EXPAND":
            build = env.get(a)
            if not (isinstance(build, tuple) and build and build[0] == "table"):
                raise Fail("EXPAND into non-tablebuild")
            tup = env.get(c)
            entries = build[1]
            if isinstance(tup, tuple) and tup and tup[0] == "args":
                for x in tup[1]:
                    entries.append(N("entry", key=None, value=clone(x)))
                tail = tup[2]
                if tail == ("vararg",):
                    entries.append(N("entry", key=None, value=N("vararg")))
                elif isinstance(tail, Node):
                    entries.append(N("entry", key=None, value=clone(tail)))
            elif tup == ("vararg",):
                entries.append(N("entry", key=None, value=N("vararg")))
            elif isinstance(tup, tuple) and tup and tup[0] == "callpack":
                entries.append(N("entry", key=None, value=clone(tup[1])))
            elif isinstance(tup, Node):
                entries.append(N("entry", key=None, value=clone(tup)))
            else:
                raise Fail("EXPAND bad tuple")
        elif op == "SETTABLE":
            bv = env.get(a)
            if isinstance(bv, tuple) and bv and bv[0] == "table":
                bv[1].append(N("entry", key=self.scalar(env.get(b)),
                               value=self.scalar(env.get(c))))
            else:
                base_t = self.scalar(bv)
                key_t = self.scalar(env.get(b))
                val_t = self.scalar(env.get(c))
                if _impure(base_t):
                    base_t = self._mat_temp(S, base_t)
                if _impure(key_t):
                    key_t = self._mat_temp(S, key_t)
                self.emit(S, N("assign",
                               targets=[N("index", base=base_t, index=key_t)],
                               exprs=[val_t]))
        elif op == "ARGS":
            fixed = [self.scalar(env.get(r)) for r in (b or [])]
            tail = None
            if c not in (0, None):
                tv = env.get(c)
                if tv == ("vararg",):
                    tail = ("vararg",)
                elif isinstance(tv, tuple) and tv and tv[0] == "callpack":
                    tail = clone(tv[1])
                elif isinstance(tv, Node):
                    tail = clone(tv)
                else:
                    raise Fail("ARGS bad tail")
            env[a] = ("args", fixed, tail)
        elif op == "TAKE":
            src = env.get(b)
            if src is None:
                env[a] = _nilnode()
            elif isinstance(src, tuple) and src and src[0] == "args":
                fixed, tail = src[1], src[2]
                if c is not None and c <= len(fixed):
                    env[a] = clone(fixed[c - 1])
                elif tail is None:
                    env[a] = _nilnode()
                elif tail == ("vararg",):
                    env[a] = ("take", ("vararg",), c - len(fixed))
                elif isinstance(tail, Node):
                    env[a] = ("take", ("call", tail), c - len(fixed))
                else:
                    raise Fail("TAKE bad tail")
            elif src == ("vararg",):
                env[a] = ("take", ("vararg",), c)
            elif isinstance(src, tuple) and src and src[0] == "callpack":
                env[a] = ("take", ("call", src[1]), c)
            else:
                raise Fail("TAKE from non-tuple")
        elif op == "VARARG":
            env[a] = ("vararg",)
        elif op == "GETTABLE":
            env[a] = N("index", base=self.scalar(env.get(b)),
                       index=self.scalar(env.get(c)))
        elif op in BINOP_OF:
            env[a] = N("binop", op=BINOP_OF[op], left=self.scalar(env.get(b)),
                       right=self.scalar(env.get(c)))
        elif op in UNOP_OF:
            env[a] = N("unop", op=UNOP_OF[op], expr=self.scalar(env.get(b)))
        elif op in CALLFAM:
            self._call_instr(S, pc)
        elif op == "TAILCALL" or op.startswith("TAILCALL"):
            self._tailcall_instr(S, pc)
        elif op == "RETURN":
            self.emit(S, N("return", exprs=self.unpack_args(env.get(a))))
        elif op == "RETURN0":
            self.emit(S, N("return", exprs=[]))
        elif op == "RETURN1":
            self.emit(S, N("return", exprs=[self.scalar(env.get(a))]))
        elif op == "RETURN2":
            self.emit(S, N("return", exprs=[self.scalar(env.get(a)),
                                            self.scalar(env.get(b))]))
        elif op == "RETURN3":
            self.emit(S, N("return", exprs=[self.scalar(env.get(a)),
                                            self.scalar(env.get(b)),
                                            self.scalar(env.get(c))]))
        elif op == "CLOSURE":
            if b is None or b < 1 or b > len(self.proto.children):
                raise Fail("CLOSURE child out of range")
            child = self.proto.children[b - 1]
            upnames = []
            for kind, idx in child.captures:
                if kind == 0:
                    if idx in self.locals:
                        upnames.append(self.locals[idx][0])
                    else:
                        upnames.append(self.register_local(idx, True))
                else:
                    if idx >= len(self.upvalue_names):
                        raise Fail("capture upvalue out of range")
                    upnames.append(self.upvalue_names[idx])
            env[a] = lift_proto(self.vm, child, upnames)
        else:
            raise Fail(f"unhandled opcode {op} at {pc}")


def _truncate_stmts(stmts):
    # Drop dead statements after break/continue/return in every block.
    out = []
    for s in stmts:
        for attr in ('body', 'elsebody'):
            b = getattr(s, attr, None)
            if b is not None and b.kind == 'block':
                b.stmts = _truncate_stmts(b.stmts)
        if s.kind == 'if':
            for el in s.elseifs:
                el.body.stmts = _truncate_stmts(el.body.stmts)
        out.append(s)
        if s.kind in ('break', 'continue', 'return'):
            break
    return out


def lift_proto(vm, proto, upvalue_names):
    L = Lifter(vm, proto, upvalue_names)
    stmts, _ = L.scan_range(0, len(L.code), dict(L.param_env))
    stmts = _truncate_stmts(stmts)
    for s in stmts:
        for n in walk_all(s):
            if n.kind == "vmjump":
                raise Fail("leftover vmjump")
            if n.kind == "vmtake":
                raise Fail("leftover vmtake")
    body = []
    if L.all_locals:
        body.append(N("localdecl", names=list(L.all_locals), exprs=[]))
    body.extend(stmts)
    return N("function", params=list(L.param_names),
             vararg=bool(proto.vararg), body=N("block", stmts=body))


def apply(root):
    analyze(root)
    if sys.getrecursionlimit() < 20000:
        sys.setrecursionlimit(20000)
    found = _find_vm(root)
    if not found:
        return False
    _ret, call, vm = found
    fn = lift_proto(vm, vm.root_proto, [])
    call.func = fn
    call.args = call.args[1:]
    analyze(root)
    return True
