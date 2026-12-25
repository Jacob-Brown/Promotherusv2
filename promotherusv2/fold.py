"""Constant folding (NumbersToExpressions reversal + general literal folding)."""
import math
from .nodes import N, clone
from .lua_value import eval_binop, eval_unop, EvalError, lua_num_to_str


def literal_value(e):
    """Return python value if e is a literal, else sentinel."""
    if e.kind == "nil":
        return None
    if e.kind == "bool":
        return e.value
    if e.kind == "number":
        return e.value
    if e.kind == "string":
        return e.value
    return _NOT_LITERAL


class _Sentinel:
    pass


_NOT_LITERAL = _Sentinel()


def is_literal(e):
    return literal_value(e) is not _NOT_LITERAL


def make_literal(v):
    if v is None:
        return N("nil")
    if isinstance(v, bool):
        return N("bool", value=v)
    if isinstance(v, float):
        return N("number", value=v)
    if isinstance(v, bytes):
        return N("string", value=v)
    raise ValueError(v)


def _finite(v):
    if isinstance(v, float) and (math.isnan(v) or math.isinf(v)):
        return False
    return True


def fold_expr(e, numbers_only=False):
    """Fold an expression tree in-place (transform-style), returns new node."""
    if e is None:
        return None
    k = e.kind
    # recurse into children generically
    for key, v in list(e.__dict__.items()):
        if key.startswith("_"):
            continue
        if hasattr(v, "kind"):
            e.__dict__[key] = fold_expr(v, numbers_only)
        elif isinstance(v, list):
            e.__dict__[key] = [fold_expr(x, numbers_only) if hasattr(x, "kind") else x for x in v]
    if k == "binop":
        return _fold_binop(e, numbers_only)
    if k == "unop":
        lv = literal_value(e.expr)
        if lv is not _NOT_LITERAL:
            if numbers_only and e.op == "not":
                return e
            try:
                r = eval_unop(e.op, lv)
            except EvalError:
                return e
            if _finite(r):
                return make_literal(r)
        return e
    if k == "index":
        # {literals...}[const] folding
        base = e.base
        if base.kind == "table" and all(
            en.value.kind in ("nil", "bool", "number", "string") for en in base.entries
        ):
            pos = 0
            idxv = literal_value(e.index)
            for en in base.entries:
                if en.key is None:
                    pos += 1
                    if isinstance(idxv, float) and idxv == pos:
                        return clone(en.value)
                elif en.key.kind == "string" and isinstance(idxv, bytes) and en.key.value == idxv:
                    return clone(en.value)
            return N("nil")
        return e
    return e


def _fold_binop(e, numbers_only):
    op = e.op
    left, right = e.left, e.right
    if op in ("and", "or"):
        lv = literal_value(left)
        if lv is not _NOT_LITERAL:
            truth = not (lv is None or lv is False)
            if op == "and":
                return clone(right) if truth else make_literal(lv)
            else:
                return make_literal(lv) if truth else clone(right)
        return e
    lv, rv = literal_value(left), literal_value(right)
    if numbers_only:
        if not (isinstance(lv, float) and isinstance(rv, float)):
            return e
    else:
        if lv is _NOT_LITERAL or rv is _NOT_LITERAL:
            # partial: literal-string concat with number literal still handled above (both lit)
            return e
    try:
        r = eval_binop(op, lv, rv)
    except EvalError:
        return e
    if not _finite(r):
        return e
    return make_literal(r)


def _has_top_level_locals(blk):
    return any(s.kind in ("localdecl", "localfunc", "fornum", "forin") for s in blk.stmts)


def fold_block(blk, numbers_only=False):
    """Fold statements in a block; splice constant ifs, drop dead whiles. Returns changed count-ish."""
    changed = False
    out = []
    for st in blk.stmts:
        st2 = fold_stmt(st, numbers_only)
        if st2 is None:
            changed = True
            continue
        if isinstance(st2, list):
            changed = True
            out.extend(st2)
            continue
        out.append(st2)
    if out != blk.stmts:
        changed = True
    blk.stmts = out
    return changed


def fold_stmt(st, numbers_only=False):
    k = st.kind
    if k == "if":
        st.cond = fold_expr(st.cond, numbers_only)
        st.body = _fb(st.body, numbers_only)
        for el in st.elseifs:
            el.cond = fold_expr(el.cond, numbers_only)
            el.body = _fb(el.body, numbers_only)
        if st.elsebody is not None:
            st.elsebody = _fb(st.elsebody, numbers_only)
        if not numbers_only:
            cv = literal_value(st.cond)
            if cv is not _NOT_LITERAL:
                truth = not (cv is None or cv is False)
                if truth:
                    return _splice(st.body)
                if st.elseifs:
                    # turn first elseif into if
                    first = st.elseifs[0]
                    ni = N("if", cond=first.cond, body=first.body,
                           elseifs=st.elseifs[1:], elsebody=st.elsebody)
                    return fold_stmt(ni, numbers_only)
                if st.elsebody is not None:
                    return _splice(st.elsebody)
                return None
        return st
    if k == "while":
        st.cond = fold_expr(st.cond, numbers_only)
        st.body = _fb(st.body, numbers_only)
        if not numbers_only:
            cv = literal_value(st.cond)
            if cv is not _NOT_LITERAL and (cv is None or cv is False):
                return None
        return st
    if k == "repeat":
        st.body = _fb(st.body, numbers_only)
        st.cond = fold_expr(st.cond, numbers_only)
        return st
    if k == "do":
        st.body = _fb(st.body, numbers_only)
        if not st.body.stmts:
            return None
        return st
    if k in ("fornum",):
        st.init = fold_expr(st.init, numbers_only)
        st.limit = fold_expr(st.limit, numbers_only)
        st.step = fold_expr(st.step, numbers_only)
        st.body = _fb(st.body, numbers_only)
        return st
    if k == "forin":
        st.exprs = [fold_expr(x, numbers_only) for x in st.exprs]
        st.body = _fb(st.body, numbers_only)
        return st
    if k == "localfunc":
        st.body = _fb(st.body, numbers_only)
        return st
    if k == "funcdecl":
        st.body = _fb(st.body, numbers_only)
        return st
    if k == "localdecl":
        st.exprs = [fold_expr(x, numbers_only) for x in st.exprs]
        return st
    if k == "assign":
        st.targets = [fold_expr(t, numbers_only) if t.kind == "index" else t for t in st.targets]
        st.exprs = [fold_expr(x, numbers_only) for x in st.exprs]
        return st
    if k == "compound":
        st.expr = fold_expr(st.expr, numbers_only)
        if st.target.kind == "index":
            st.target = fold_expr(st.target, numbers_only)
        return st
    if k == "callstmt":
        st.expr = fold_expr(st.expr, numbers_only)
        return st
    if k == "return":
        st.exprs = [fold_expr(x, numbers_only) for x in st.exprs]
        return st
    return st


def _fb(blk, numbers_only):
    fold_block(blk, numbers_only)
    return blk


def _splice(blk):
    if _has_top_level_locals(blk):
        return N("do", body=blk)
    return list(blk.stmts)


def fold_tree(root, numbers_only=False):
    """Fold a whole top block (used repeatedly by the orchestrator)."""
    if root.kind == "block":
        fold_block(root, numbers_only)
        # also fold inside nested functions reached via expressions:
        _fold_nested(root, numbers_only)
    return root


def _fold_nested(blk, numbers_only):
    # fold_stmt/fold_block already recurses into function bodies via localfunc/funcdecl,
    # but function literals appear inside expressions; handle by walking expression
    # function nodes and folding their bodies.
    from .nodes import walk_all
    for n in walk_all(blk):
        if n.kind == "function":
            fold_block(n.body, numbers_only)
