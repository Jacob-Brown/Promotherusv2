"""Final cleanup: unwrap WrapInFunction, strip unused varargs, dead code,
and variable renaming."""
from .nodes import N, walk_all
from .scope import analyze
from .util import all_blocks, refs_to
from .lua_value import is_ident, KEYWORDS


def _is_vararg_call_wrap(st):
    if st.kind != "return" or len(st.exprs) != 1:
        return None
    e = st.exprs[0]
    if e.kind != "call":
        return None
    fn = e.func
    if fn.kind != "function":
        return None
    if fn.params or not fn.vararg:
        return None
    if len(e.args) != 1 or e.args[0].kind != "vararg":
        return None
    return fn


def unwrap_wrap_in_function(root):
    changed = False
    for blk in all_blocks(root):
        # only when it's the last statement (or only statement) form
        new = []
        for idx, st in enumerate(blk.stmts):
            fn = _is_vararg_call_wrap(st)
            if fn is not None and idx == len(blk.stmts) - 1:
                changed = True
                new.extend(fn.body.stmts)
            else:
                new.append(st)
        blk.stmts = new
    return changed


def _contains_own_vararg(blk):
    found = [False]

    def rec(node):
        if found[0]:
            return
        if node.kind in ("function", "localfunc", "funcdecl") and node is not blk:
            return
        if node.kind == "vararg":
            found[0] = True
            return
        for _k, _i, ch in _children(node):
            rec(ch)

    rec(blk)
    return found[0]


def _children(node):
    from .nodes import iter_children
    return list(iter_children(node))


def strip_unused_vararg(root):
    changed = False
    for n in walk_all(root):
        if n.kind in ("function", "localfunc", "funcdecl") and getattr(n, "vararg", False):
            if not _contains_own_vararg(n.body):
                n.vararg = False
                changed = True
    return changed


def _pure(e):
    if e is None:
        return True
    k = e.kind
    if k in ("nil", "bool", "number", "string", "var"):
        return True
    if k == "binop":
        return _pure(e.left) and _pure(e.right)
    if k == "unop":
        return _pure(e.expr)
    if k == "table":
        return all(_pure(en.value) and (en.key is None or _pure(en.key)) for en in e.entries)
    if k == "function":
        return True
    return False


def dead_code(root):
    changed = False
    # drop statements after return in each block
    for blk in all_blocks(root):
        for i, st in enumerate(blk.stmts):
            if st.kind == "return" and i != len(blk.stmts) - 1:
                blk.stmts = blk.stmts[:i + 1]
                changed = True
                break
    # unused local decl names (pure RHS), unused local functions
    analyze(root)
    for blk in all_blocks(root):
        keep = []
        for st in blk.stmts:
            if st.kind == "localdecl":
                binds = getattr(st, "_bindings", []) or []
                names = []
                exprs = []
                removed = False
                for i, nm in enumerate(st.names):
                    b = binds[i] if i < len(binds) else None
                    e = st.exprs[i] if i < len(st.exprs) else None
                    if b is not None and not refs_to(root, b) and _pure(e):
                        removed = True
                        continue
                    names.append(nm)
                    if e is not None:
                        exprs.append(e)
                if removed:
                    changed = True
                    if names:
                        keep.append(N("localdecl", names=names, exprs=exprs))
                    continue
                keep.append(st)
            elif st.kind == "localfunc":
                binds = getattr(st, "_bindings", []) or []
                b = binds[0] if binds else None
                if b is not None:
                    refs = refs_to(root, b)
                    # references only from within its own body = recursive-only stand-alone
                    own = {id(x) for x in walk_all(st)}
                    external = [r for r in refs if id(r) not in own]
                    if not external:
                        changed = True
                        continue
                keep.append(st)
            else:
                keep.append(st)
        blk.stmts = keep
    # `local x` + `x = function...` -> local function
    analyze(root)
    for blk in all_blocks(root):
        i = 0
        while i + 1 < len(blk.stmts):
            a, b = blk.stmts[i], blk.stmts[i + 1]
            if a.kind == "localdecl" and not a.exprs and len(a.names) == 1 \
               and b.kind == "assign" and len(b.targets) == 1 and len(b.exprs) == 1 \
               and b.targets[0].kind == "var" and b.exprs[0].kind == "function":
                ba = (getattr(a, "_bindings", []) or [None])[0]
                tid = getattr(b.targets[0], "_binding", None)
                if ba is not None and ba is tid:
                    fn = b.exprs[0]
                    blk.stmts[i:i + 2] = [N("localfunc", name=a.names[0], params=fn.params,
                                            vararg=fn.vararg, body=fn.body)]
                    changed = True
                    continue
            i += 1
    return changed


def _hint_for_binding(root, binding):
    # look at declaration expr / first assignment RHS
    candidates = []
    for n in walk_all(root):
        if n.kind == "localdecl":
            binds = getattr(n, "_bindings", []) or []
            for b, e in zip(binds, n.exprs):
                if b is binding:
                    candidates.append(e)
        if n.kind == "assign":
            for t, e in zip(n.targets, n.exprs):
                if t.kind == "var" and getattr(t, "_binding", None) is binding:
                    candidates.append(e)
    for e in candidates:
        if e.kind == "var" and getattr(e, "_binding", None) is None and is_ident(e.name) and e.name not in KEYWORDS:
            return e.name
        if e.kind == "index" and e.base.kind == "var" and getattr(e.base, "_binding", None) is None \
           and e.base.name in ("string", "table", "math", "os", "io", "debug", "coroutine") \
           and e.index.kind == "string":
            nm = e.index.value.decode("latin-1")
            if is_ident(nm) and nm not in KEYWORDS:
                return nm
        if e.kind == "string":
            pass
    return None


def rename_variables(root):
    analyze(root)
    bindings = []
    seen = set()
    order = {}
    counter = [0]
    for n in walk_all(root):
        for attr in ("_bindings", "_param_bindings", "_binding"):
            v = getattr(n, attr, None)
            if v is None:
                continue
            items = v if isinstance(v, list) else [v]
            for b in items:
                if b is not None and b.id not in seen:
                    seen.add(b.id)
                    bindings.append(b)
                    order[b.id] = counter[0]; counter[0] += 1
    used = set(KEYWORDS) | {"_ENV", "arg"}
    # never shadow a global that is read free in the program
    for n in walk_all(root):
        if n.kind == "var" and getattr(n, "_binding", None) is None:
            used.add(n.name)
    counters = {}

    def fresh(base):
        if base == "arg":
            n = counters.get("arg", 1)
            while True:
                cand = f"arg{n}"
                counters["arg"] = n + 1
                if cand not in used:
                    used.add(cand)
                    return cand
        if base not in used:
            used.add(base)
            return base
        n = counters.get(base, 2)
        while True:
            cand = f"{base}{n}"
            n += 1
            if cand not in used:
                used.add(cand)
                counters[base] = n
                return cand

    for b in bindings:
        hint = _hint_for_binding(root, b)
        if hint:
            base = hint
        elif b.kind == "param":
            base = "arg"
        elif b.kind == "for":
            base = "i"
        elif b.kind == "localfunc":
            base = "fn"
        else:
            base = "v"
        b.name = fresh(base)
    for n in walk_all(root):
        if n.kind == "localdecl":
            binds = getattr(n, "_bindings", []) or []
            new_names = []
            for i in range(len(n.names)):
                new_names.append(binds[i].name if i < len(binds) else n.names[i])
            n.names = new_names
        if n.kind == "localfunc":
            binds = getattr(n, "_bindings", []) or []
            if binds:
                n.name = binds[0].name
        if n.kind == "funcdecl":
            b = getattr(n, "_binding", None)
            if b is not None:
                n.name = b.name
        if n.kind == "fornum":
            binds = getattr(n, "_bindings", []) or []
            if binds:
                n.var = binds[0].name
        if n.kind == "forin":
            binds = getattr(n, "_bindings", []) or []
            new_vars = []
            for i in range(len(n.vars)):
                new_vars.append(binds[i].name if i < len(binds) else n.vars[i])
            n.vars = new_vars
        if n.kind in ("function", "localfunc", "funcdecl"):
            binds = getattr(n, "_param_bindings", []) or []
            if binds:
                new_params = []
                for i in range(len(n.params)):
                    if i < len(binds):
                        new_params.append(binds[i].name)
                    else:
                        new_params.append(n.params[i])
                n.params = new_params
        if n.kind == "var":
            b = getattr(n, "_binding", None)
            if b is not None:
                n.name = b.name
    return root

def strip_loop_jumps(root):
    """Trailing continue/break at end of a loop body are dead; mid-body
    continue becomes goto+label (Lua 5.1 has no continue)."""
    changed = False
    counter = [0]

    def visit_block(blk, in_loop):
        nonlocal changed
        # process nested blocks first
        for st in blk.stmts:
            b = getattr(st, "body", None)
            if b is not None and b.kind == "block":
                visit_block(b, in_loop or st.kind in ("while", "repeat", "fornum", "forin"))
            if st.kind == "if":
                visit_block(st.body, in_loop)
                for el in st.elseifs:
                    visit_block(el.body, in_loop)
                if st.elsebody is not None:
                    visit_block(st.elsebody, in_loop)
        return

    def process_loop_body(body_blk):
        nonlocal changed
        if body_blk is None:
            return
        stmts = body_blk.stmts
        # strip trailing continue/break (recursively into trailing ifs? keep simple)
        while stmts and stmts[-1].kind in ("continue", "break"):
            stmts.pop()
            changed = True
        # mid-body continues -> goto label at end
        has_mid = any(st.kind == "continue" for st in stmts)
        if has_mid:
            counter[0] += 1
            lbl = f"__continue_{counter[0]}"
            for i, st in enumerate(stmts):
                if st.kind == "continue":
                    stmts[i] = N("goto", label=lbl)
                    changed = True
            stmts.append(N("label", label=lbl))
        body_blk.stmts = stmts

    def walk_loops(node):
        if getattr(node, "kind", None) in ("while", "repeat", "fornum", "forin"):
            process_loop_body(getattr(node, "body", None))
        for _k, _i, ch in _children(node):
            walk_loops(ch)

    walk_loops(root)
    # trailing bare return at end of any block -> drop
    for blk in all_blocks(root):
        if blk.stmts and blk.stmts[-1].kind == "return" and not blk.stmts[-1].exprs:
            # only drop if it's the chunk top block end or function end: safe anywhere it's last
            blk.stmts = blk.stmts[:-1]
            changed = True
    return changed


def _children(node):
    from .nodes import iter_children
    return list(iter_children(node))


def propagate_literals(root):
    """Replace reads of singly-assigned literal locals with the literal."""
    from .fold import literal_value, _NOT_LITERAL
    analyze(root)
    # binding id -> (literal node, write count, [write stmts])
    writes = {}
    def note_write(b, e, stmt):
        if b is None:
            return
        writes.setdefault(b.id, []).append((e, stmt, b))
    for n in walk_all(root):
        if n.kind == "localdecl":
            binds = getattr(n, "_bindings", []) or []
            for b, e in zip(binds, n.exprs):
                note_write(b, e, n)
        elif n.kind == "localfunc":
            binds = getattr(n, "_bindings", []) or []
            if binds:
                note_write(binds[0], None, n)
        elif n.kind == "assign":
            for t, e in zip(n.targets, n.exprs):
                if t.kind == "var":
                    note_write(getattr(t, "_binding", None), e, n)
        elif n.kind == "compound":
            if n.target.kind == "var":
                note_write(getattr(n.target, "_binding", None), None, n)
    good = {}
    for bid, ws in writes.items():
        if len(ws) != 1:
            continue
        e, stmt, b = ws[0]
        if e is None:
            continue
        if e.kind == "var":
            sb = getattr(e, "_binding", None)
            if sb is None or len(writes.get(sb.id, [])) != 1:
                continue
            good[bid] = (e, stmt, b)
            continue
        lv = literal_value(e)
        if lv is _NOT_LITERAL or e.kind not in ("number", "string", "bool", "nil"):
            continue
        good[bid] = (e, stmt, b)
    if not good:
        return False
    # mark assignment targets so they are never replaced
    target_ids = set()
    for n in walk_all(root):
        if n.kind == "assign":
            for t in n.targets:
                if t.kind == "var":
                    target_ids.add(id(t))
        elif n.kind == "compound" and n.target.kind == "var":
            target_ids.add(id(n.target))
    changed = False
    read_counts = {bid: 0 for bid in good}
    def repl(node):
        nonlocal changed
        if node.kind == "var" and id(node) not in target_ids:
            b = getattr(node, "_binding", None)
            if b is not None and b.id in good:
                read_counts[b.id] += 1
                changed = True
                return clone_node(good[b.id][0])
        return None
    from .nodes import transform
    transform(root, repl)
    # remove defining assigns whose binding is now unread (only plain assigns)
    if changed:
        for blk in all_blocks(root):
            keep = []
            for st in blk.stmts:
                drop = False
                if st.kind == "assign" and len(st.targets) == 1 and st.targets[0].kind == "var":
                    b = getattr(st.targets[0], "_binding", None)
                    if b is not None and b.id in good and read_counts.get(b.id, 0) == 0:
                        drop = True
                if not drop:
                    keep.append(st)
            blk.stmts = keep
    return changed


def clone_node(n):
    from .nodes import clone
    return clone(n)


_FUNC_KINDS = ("function", "localfunc", "funcdecl")


def _shallow_blocks_and_decls(Pnode, Pbody):
    """Blocks of P not inside nested functions, plus bindings declared in P."""
    blocks = []
    declared = {}  # id -> binding

    def rec(node):
        if not hasattr(node, "kind"):
            return
        if node is not Pnode and node.kind in _FUNC_KINDS:
            return
        if node.kind == "block":
            blocks.append(node)
        if node.kind == "localdecl":
            for b in getattr(node, "_bindings", []) or []:
                if b.kind != "for":
                    declared[b.id] = b
            return
        if node.kind == "localfunc":
            for b in getattr(node, "_bindings", []) or []:
                if b.kind != "for":
                    declared[b.id] = b
            return
        for k, v in list(node.__dict__.items()):
            if k.startswith("_"):
                continue
            if v is None or (isinstance(v, str)) or (isinstance(v, (int, float, bool, bytes))):
                continue
            if hasattr(v, "kind"):
                rec(v)
            elif isinstance(v, list):
                for it in v:
                    if hasattr(it, "kind"):
                        rec(it)

    rec(Pbody)
    if Pnode is not None:
        for b in getattr(Pnode, "_param_bindings", []) or []:
            declared[b.id] = b
    return blocks, declared


def _captured_ids(Pnode, Pbody, declared_ids):
    captured = set()

    def rec(node, nested):
        if not hasattr(node, "kind"):
            return
        now_nested = nested or (node is not Pnode and node.kind in _FUNC_KINDS)
        if node.kind == "var" and now_nested:
            b = getattr(node, "_binding", None)
            if b is not None and b.id in declared_ids:
                captured.add(b.id)
        for k, v in list(node.__dict__.items()):
            if k.startswith("_"):
                continue
            if v is None or isinstance(v, (str, int, float, bool, bytes)):
                continue
            if hasattr(v, "kind"):
                rec(v, now_nested)
            elif isinstance(v, list):
                for it in v:
                    if hasattr(it, "kind"):
                        rec(it, now_nested)

    rec(Pbody, False)
    return captured


def _pack_one_function(root, Pnode, Pbody):
    """If P's locals captured by nested functions exceed Lua's 60-upvalue
    limit (use 50 as trigger), pack them into a single _UPV table local."""
    blocks, declared = _shallow_blocks_and_decls(Pnode, Pbody)
    if not declared:
        return False
    captured = _captured_ids(Pnode, Pbody, set(declared.keys()))
    # only packable kinds (not for-vars)
    captured = {i for i in captured if declared[i].kind != "for"}
    if len(captured) <= 50:
        return False
    packed = sorted(captured, key=lambda i: declared[i].name)
    index_of = {bid: k + 1 for k, bid in enumerate(packed)}

    used_names = set()
    for n in walk_all(Pbody):
        if n.kind == "var":
            used_names.add(n.name)
    base = "_UPV"
    upv_name = base
    suffix = 0
    while upv_name in used_names:
        suffix += 1
        upv_name = f"{base}{suffix}"

    def upv_index(bid):
        return N("index", base=N("var", name=upv_name),
                 index=N("number", value=float(index_of[bid])))

    # 1. replace references (binding-based) with _UPV[i] accesses
    from .nodes import transform
    packed_set = set(packed)

    def repl(node):
        if node.kind == "var":
            b = getattr(node, "_binding", None)
            if b is not None and b.id in packed_set:
                return upv_index(b.id)
        return None

    transform(Pbody, repl)

    # 2. rewrite declarations in shallow blocks
    param_packed = []
    if Pnode is not None:
        for b in getattr(Pnode, "_param_bindings", []) or []:
            if b.id in packed_set:
                param_packed.append(b)
    for blk in blocks:
        new_stmts = []
        for st in blk.stmts:
            if st.kind == "localdecl":
                binds = getattr(st, "_bindings", []) or []
                keep_names, keep_exprs, assigns = [], [], []
                for j, nm in enumerate(st.names):
                    b = binds[j] if j < len(binds) else None
                    e = st.exprs[j] if j < len(st.exprs) else None
                    if b is not None and b.id in packed_set:
                        if e is not None:
                            assigns.append(N("assign", targets=[upv_index(b.id)], exprs=[e]))
                    else:
                        keep_names.append(nm)
                        keep_exprs.append(e)
                if keep_names:
                    exprs = [e for e in keep_exprs if e is not None]
                    new_stmts.append(N("localdecl", names=keep_names, exprs=exprs))
                new_stmts.extend(assigns)
            elif st.kind == "localfunc":
                binds = getattr(st, "_bindings", []) or []
                b = binds[0] if binds else None
                if b is not None and b.id in packed_set:
                    fn = N("function", params=list(st.params), vararg=st.vararg, body=st.body)
                    new_stmts.append(N("assign", targets=[upv_index(b.id)], exprs=[fn]))
                else:
                    new_stmts.append(st)
            else:
                new_stmts.append(st)
        blk.stmts = new_stmts

    # 3. insert _UPV declaration and param initializations at body start
    prelude = [N("localdecl", names=[upv_name], exprs=[N("table", entries=[])])]
    for b in param_packed:
        prelude.append(N("assign", targets=[upv_index(b.id)],
                         exprs=[N("var", name=b.name)]))
    Pbody.stmts = prelude + list(Pbody.stmts)
    return True


def split_big_assigns(root):
    """Lua 5.1 parser register limit: a multi-assignment whose target count
    plus active locals exceeds ~250 registers fails with 'function or
    expression too complex'. Rewrite big assignments/declarations through
    a temp table: local _at = {exprs}; t1 = _at[1]; ..."""
    used = set()
    for n in walk_all(root):
        if n.kind == "var":
            used.add(n.name)
        elif n.kind == "localdecl":
            used.update(n.names)
    counter = [0]

    def fresh_tmp():
        while True:
            counter[0] += 1
            nm = f"_atmp{counter[0]}"
            if nm not in used:
                used.add(nm)
                return nm

    changed = False
    for blk in all_blocks(root):
        new_stmts = []
        for st in blk.stmts:
            if st.kind == "assign" and len(st.targets) > 30 and len(st.exprs) == len(st.targets):
                tmp = fresh_tmp()
                entries = [N("entry", key=None, value=e, named=False) for e in st.exprs]
                new_stmts.append(N("localdecl", names=[tmp], exprs=[N("table", entries=entries)]))
                for i, t in enumerate(st.targets):
                    new_stmts.append(N("assign", targets=[t],
                                       exprs=[N("index", base=N("var", name=tmp),
                                                index=N("number", value=float(i + 1)))]))
                changed = True
            elif st.kind == "localdecl" and len(st.names) > 30 and len(st.exprs) == len(st.names):
                tmp = fresh_tmp()
                entries = [N("entry", key=None, value=e, named=False) for e in st.exprs]
                new_stmts.append(N("localdecl", names=[tmp], exprs=[N("table", entries=entries)]))
                new_stmts.append(N("localdecl", names=list(st.names), exprs=[]))
                for i, nm in enumerate(st.names):
                    new_stmts.append(N("assign", targets=[N("var", name=nm)],
                                       exprs=[N("index", base=N("var", name=tmp),
                                                index=N("number", value=float(i + 1)))]))
                changed = True
            else:
                new_stmts.append(st)
        blk.stmts = new_stmts
    return changed


def pack_upvalues(root):
    changed = False
    for _ in range(20):
        analyze(root)
        funcs = [(None, root)]
        for n in walk_all(root):
            if n.kind in _FUNC_KINDS:
                funcs.append((n, n.body))
        did = False
        for Pnode, Pbody in funcs:
            if _pack_one_function(root, Pnode, Pbody):
                did = True
                changed = True
                break
        if not did:
            break
    return changed


def apply(root):
    changed = False
    changed = strip_loop_jumps(root) or changed
    changed = propagate_literals(root) or changed
    changed = unwrap_wrap_in_function(root) or changed
    changed = strip_unused_vararg(root) or changed
    changed = split_big_assigns(root) or changed
    changed = pack_upvalues(root) or changed
    # dead code loop (bindings change after removals)
    for _ in range(4):
        if not dead_code(root):
            break
        changed = True
    return changed
