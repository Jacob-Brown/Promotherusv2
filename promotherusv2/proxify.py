"""ProxifyLocals deobfuscation.

Each proxified local is a setmetatable proxy:
  local x = setmetatable({[VAL]=init}, {[SET]=fn(self,a) self[VAL]=a end,
                                       [GET]=fn(self,a) return self[VAL] end})
Reads become GET_OP(x, randomLiteral); single-target writes become
emptyFn(SET_OP(x, rhs)) call statements; other writes become x[VAL] = rhs.
"""
from .nodes import N, Node, clone, walk_all
from .scope import analyze
from .util import all_blocks, refs_to

KEY_TO_OP = {"__add": "+", "__sub": "-", "__mul": "*", "__div": "/", "__pow": "^", "__concat": ".."}
OP_TO_KEY = {v: k for k, v in KEY_TO_OP.items()}


def _is_global(node, name):
    return node.kind == "var" and node.name == name and getattr(node, "_binding", None) is None


def _setmetatable_bindings(root):
    """Bindings aliased to global setmetatable."""
    out = set()
    for n in walk_all(root):
        if n.kind == "localdecl":
            binds = getattr(n, "_bindings", []) or []
            for b, e in zip(binds, n.exprs):
                if _is_global(e, "setmetatable"):
                    out.add(b.id)
            if len(n.exprs) == 1 and _is_global(n.exprs[0], "setmetatable"):
                for b in binds:
                    out.add(b.id)
    return out


def _is_setmetatable_call(node, sm_ids):
    if node.kind != "call" or len(node.args) != 2:
        return False
    f = node.func
    if _is_global(f, "setmetatable"):
        return True
    if f.kind == "var" and getattr(f, "_binding", None) is not None and f._binding.id in sm_ids:
        return True
    return False


def _fn_body_single(fn, kind, value_name):
    """Check set/get function body patterns. kind: 'set'|'get'."""
    if fn.kind != "function" or len(fn.params) != 2:
        return False
    selfp, argp = fn.params
    body = fn.body.stmts
    if kind == "set":
        if len(body) != 1 or body[0].kind != "assign" or len(body[0].targets) != 1 or len(body[0].exprs) != 1:
            return False
        t, e = body[0].targets[0], body[0].exprs[0]
        return (t.kind == "index" and t.base.kind == "var" and t.base.name == selfp
                and t.index.kind == "string" and t.index.value == value_name
                and e.kind == "var" and e.name == argp)
    else:
        if len(body) != 1 or body[0].kind != "return" or len(body[0].exprs) != 1:
            return False
        e = body[0].exprs[0]
        if e.kind == "index" and e.base.kind == "var" and e.base.name == selfp \
           and e.index.kind == "string" and e.index.value == value_name:
            return True
        if e.kind == "call" and len(e.args) == 2 and _is_global(e.func, "rawget") \
           and e.args[0].kind == "var" and e.args[0].name == selfp \
           and e.args[1].kind == "string" and e.args[1].value == value_name:
            return True
        return False


def _proxy_info(call, sm_ids):
    """If call is a proxify setmetatable call, return info dict."""
    if not _is_setmetatable_call(call, sm_ids):
        return None
    vt, mt = call.args
    if vt.kind != "table" or len(vt.entries) != 1:
        return None
    ven = vt.entries[0]
    if ven.key is None or ven.key.kind != "string":
        return None
    value_name = ven.key.value
    if mt.kind != "table" or len(mt.entries) != 2:
        return None
    info = {"value_name": value_name, "init": ven.value, "set_key": None, "get_key": None}
    for en in mt.entries:
        if en.key is None or en.key.kind != "string":
            return None
        key = en.key.value.decode("latin-1")
        if _fn_body_single(en.value, "set", value_name):
            info["set_key"] = key
        elif _fn_body_single(en.value, "get", value_name):
            info["get_key"] = key
        else:
            return None
    if info["set_key"] is None or info["get_key"] is None:
        return None
    return info


def _collect(root):
    sm_ids = _setmetatable_bindings(root)
    infos = {}  # binding id -> (binding, info, decl_stmt_kind)
    for blk in all_blocks(root):
        for st in blk.stmts:
            if st.kind == "localdecl":
                binds = getattr(st, "_bindings", []) or []
                for b, e in zip(binds, st.exprs):
                    if e.kind == "call":
                        info = _proxy_info(e, sm_ids)
                        if info:
                            infos[b.id] = (b, info)
            elif st.kind == "assign" and len(st.targets) == 1 and len(st.exprs) == 1:
                t, e = st.targets[0], st.exprs[0]
                if t.kind == "var" and e.kind == "call":
                    info = _proxy_info(e, sm_ids)
                    if info:
                        b = getattr(t, "_binding", None)
                        if b is not None:
                            infos[b.id] = (b, info)
    return infos, sm_ids


def _is_empty_fn_binding(root, binding):
    for n in walk_all(root):
        if n.kind == "localdecl":
            binds = getattr(n, "_bindings", []) or []
            for b, e in zip(binds, n.exprs):
                if b is binding and e.kind == "function" and not e.body.stmts and not e.params and not e.vararg:
                    return True
    return False


def _is_random_literal(node, binding):
    # string/number/bool literal, or table of literals not referencing binding
    if node.kind in ("string", "number", "bool", "nil"):
        return True
    if node.kind == "table":
        for x in walk_all(node):
            if x.kind == "var" and getattr(x, "_binding", None) is binding:
                return False
        return True
    return False


def apply(root):
    analyze(root)
    infos, sm_ids = _collect(root)
    if not infos:
        return False
    changed = [False]

    def info_of(binding):
        if binding is None:
            return None
        ent = infos.get(binding.id)
        return ent[1] if ent else None

    empty_fns = set()
    for n in walk_all(root):
        if n.kind == "localdecl":
            binds = getattr(n, "_bindings", []) or []
            for b, e in zip(binds, n.exprs):
                if e.kind == "function" and not e.body.stmts and not e.params and not e.vararg:
                    empty_fns.add(b.id)

    def unwrap_init(node):
        if node.kind == "call":
            info = _proxy_info(node, sm_ids)
            if info:
                changed[0] = True
                import copy as _copy
                return _copy.deepcopy(info["init"])
        return None

    # 1) unwrap initializers (localdecl exprs + assign RHS)
    def tx1(node):
        r = unwrap_init(node)
        return r

    from .nodes import transform
    transform(root, tx1)

    # 2) statement-level writes via emptyFn(SET_OP(x, rhs))
    for blk in all_blocks(root):
        new_stmts = []
        for st in blk.stmts:
            repl = _try_empty_write(st, infos, empty_fns)
            if repl is not None:
                changed[0] = True
                new_stmts.append(repl)
            else:
                new_stmts.append(st)
        blk.stmts = new_stmts

    # 3) reads and index-target writes (top-down-aware expression transform)
    _transform_exprs(root, infos, changed)

    # 4) assignment targets x[VAL] = rhs at statement level (also inside parallel assigns)
    for n in walk_all(root):
        if n.kind == "assign":
            for t in n.targets:
                if t.kind == "index" and t.base.kind == "var":
                    b = getattr(t.base, "_binding", None)
                    info = info_of(b)
                    if info and t.index.kind == "string" and t.index.value == info["value_name"] \
                       and not getattr(t, "_proxied_unwrapped", False):
                        t._to_var = True
            # apply conversions
            new_targets = []
            for t in n.targets:
                if getattr(t, "_to_var", False):
                    v = N("var", name=t.base.name)
                    v._binding = getattr(t.base, "_binding", None)
                    new_targets.append(v)
                    changed[0] = True
                else:
                    new_targets.append(t)
            n.targets = new_targets
        if n.kind == "funcdecl":
            b = getattr(n, "_binding", None)
            info = info_of(b)
            if info and n.indices and n.indices[0] == info["value_name"].decode("latin-1"):
                n.indices = n.indices[1:]
                changed[0] = True

    if changed[0]:
        # remove setmetatable alias + empty fn decls if now unused
        analyze(root)
        for blk in all_blocks(root):
            keep = []
            for st in blk.stmts:
                if st.kind == "localdecl" and len(st.exprs) == len(st.names):
                    binds = getattr(st, "_bindings", []) or []
                    drop = False
                    if len(binds) == len(st.names) and st.names:
                        if all(b.id in sm_ids or b.id in empty_fns for b in binds) and \
                           all(not refs_to(root, b) for b in binds):
                            drop = True
                    if drop:
                        changed[0] = True
                        continue
                keep.append(st)
            blk.stmts = keep
    return changed[0]


def _try_empty_write(st, infos, empty_fns):
    if st.kind != "callstmt":
        return None
    call = st.expr
    if call.kind != "call" or len(call.args) != 1:
        return None
    f = call.func
    if f.kind != "var" or getattr(f, "_binding", None) is None or f._binding.id not in empty_fns:
        return None
    arg = call.args[0]
    # SET_OP(x, rhs): binop or index
    target = None
    rhs = None
    if arg.kind == "binop" and arg.left.kind == "var":
        b = getattr(arg.left, "_binding", None)
        ent = infos.get(b.id) if b else None
        if ent and OP_TO_KEY.get(arg.op) == ent[1]["set_key"]:
            target, rhs = arg.left, arg.right
    elif arg.kind == "index" and arg.base.kind == "var":
        b = getattr(arg.base, "_binding", None)
        ent = infos.get(b.id) if b else None
        if ent and ent[1]["set_key"] == "__index":
            target, rhs = arg.base, arg.index
    if target is None:
        return None
    v = N("var", name=target.name)
    v._binding = getattr(target, "_binding", None)
    return N("assign", targets=[v], exprs=[rhs])


def _transform_exprs(node, infos, changed):
    """Recursive expression rewrite. Marks unwrapped index results so parent
    user-indexes are not mistaken for __index gets."""
    if not isinstance(node, Node):
        return node

    def info_of_var(v):
        if v.kind != "var":
            return None
        b = getattr(v, "_binding", None)
        if b is None:
            return None
        ent = infos.get(b.id)
        return ent[1] if ent else None

    def rec(e, is_index_base=False):
        if not isinstance(e, Node):
            return e
        k = e.kind
        # get-read patterns
        if k == "binop" and e.left.kind == "var":
            info = info_of_var(e.left)
            if info and OP_TO_KEY.get(e.op) == info["get_key"] and _is_random_literal(e.right, getattr(e.left, "_binding", None)):
                changed[0] = True
                v = N("var", name=e.left.name)
                v._binding = getattr(e.left, "_binding", None)
                return v
        if k == "index" and e.base.kind == "var" and not getattr(e, "_proxied_unwrapped", False):
            info = info_of_var(e.base)
            if info and info["get_key"] == "__index" and _is_random_literal(e.index, getattr(e.base, "_binding", None)) \
               and not (e.index.kind == "string" and e.index.value == info["value_name"]):
                changed[0] = True
                v = N("var", name=e.base.name)
                v._binding = getattr(e.base, "_binding", None)
                v._unwrapped_get = True
                return v
        # recurse
        if k == "index":
            e.base = rec(e.base, is_index_base=True)
            # if base was unwrapped from a get, this whole index is a user
            # access: mark it so it isn't re-matched as a get later
            if getattr(e.base, "_unwrapped_get", False):
                e._proxied_unwrapped = True
                e.base._unwrapped_get = False
            e.index = rec(e.index)
            return e
        for key, val in list(e.__dict__.items()):
            if key.startswith("_"):
                continue
            if isinstance(val, Node):
                e.__dict__[key] = rec(val)
            elif isinstance(val, list):
                e.__dict__[key] = [rec(x) if isinstance(x, Node) else x for x in val]
        return e

    # walk statement tree applying rec to expression subtrees is complex;
    # instead apply rec at every node (rec itself recurses fully, so just
    # call it on the root's expression-bearing children via generic walk).
    # Simplest correct approach: run rec on root; statements are nodes too
    # and rec's generic branch recurses into all children.
    rec(node)
    # fix: var nodes created from __index gets need _unwrapped_get when they
    # came from an index-get: handled by marking at creation below.
    return node
