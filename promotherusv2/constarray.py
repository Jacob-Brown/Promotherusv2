"""ConstantArray deobfuscation: rotate/shuffle + base64/base85/mixed decoding,
wrapper functions (global and per-scope local wrappers), and generic
literal-table inlining (also undoes CFF string pools / VM string hoists)."""
from .nodes import N, Node, clone, walk_all, transform
from .scope import analyze
from .util import all_blocks, find_block_containing, refs_to, assignments_to, binding_of
from .fold import literal_value, _NOT_LITERAL, fold_expr


# --------------------------------------------------------------------------
# base64 / base85 decoding
# --------------------------------------------------------------------------

def decode_base64(data, lookup):
    parts = bytearray()
    value = 0
    count = 0
    i = 0
    n = len(data)
    while i < n:
        ch = data[i:i+1]
        code = lookup.get(ch)
        if code is not None:
            value += code * (64 ** (3 - count))
            count += 1
            if count == 4:
                count = 0
                parts.append(value // 65536)
                parts.append((value % 65536) // 256)
                parts.append(value % 256)
                value = 0
        elif ch == b"=":
            parts.append(value // 65536)
            if i >= n - 1 or data[i+1:i+2] != b"=":
                parts.append((value % 65536) // 256)
            break
        i += 1
    return bytes(parts)


def decode_base85(data, lookup):
    parts = bytearray()
    i = 0
    n = len(data)
    while i < n:
        remain = n - i
        count = 5 if remain >= 5 else remain
        value = 0
        valid = count > 1
        for j in range(5):
            if j < count:
                code = lookup.get(data[i+j:i+j+1])
                if code is None:
                    valid = False
                    break
            else:
                code = 84
            value = value * 85 + code
        if valid:
            b1 = (value // 16777216) % 256
            b2 = (value // 65536) % 256
            b3 = (value // 256) % 256
            b4 = value % 256
            for b in (b1, b2, b3, b4)[:count - 1]:
                parts.append(b)
        i += count
    return bytes(parts)


class Decoder:
    def __init__(self, mode, lookup64=None, lookup85=None, prefix64=None, prefix85=None):
        self.mode = mode  # none|base64|base85|mixed
        self.lookup64 = lookup64 or {}
        self.lookup85 = lookup85 or {}
        self.prefix64 = prefix64
        self.prefix85 = prefix85

    def decode(self, data):
        if self.mode == "none" or not isinstance(data, (bytes, bytearray)):
            return data
        data = bytes(data)
        if self.mode == "base64":
            return decode_base64(data, self.lookup64)
        if self.mode == "base85":
            return decode_base85(data, self.lookup85)
        if self.mode == "mixed":
            if data[:1] == self.prefix64:
                return decode_base64(data[1:], self.lookup64)
            if data[:1] == self.prefix85:
                return decode_base85(data[1:], self.lookup85)
            return data
        return data


# --------------------------------------------------------------------------
# system detection helpers
# --------------------------------------------------------------------------

def _table_literal_entries(tbl):
    """tbl node -> list of literal nodes (positional), or None."""
    if tbl is None or tbl.kind != "table":
        return None
    out = []
    for en in tbl.entries:
        if en.key is not None:
            return None
        if en.value.kind not in ("string", "number", "bool", "nil"):
            return None
        out.append(en.value)
    return out


def _find_arr_decl(root):
    """Yield (block, stmt, binding, entries) for literal array candidates."""
    for blk in all_blocks(root):
        for st in blk.stmts:
            if st.kind != "localdecl" or len(st.names) != 1 or len(st.exprs) != 1:
                continue
            entries = _table_literal_entries(st.exprs[0])
            if entries is None or len(entries) < 1:
                continue
            binds = getattr(st, "_bindings", None)
            if not binds:
                continue
            yield blk, st, binds[0], entries


def _rotate_segments(root, arr_binding):
    """Detect the ConstantArray rotate for-loop; return (shift, len) or None."""
    arr_refs = refs_to(root, arr_binding)
    arr_ids = {id(x) for x in arr_refs}
    for blk in all_blocks(root):
        for st in blk.stmts:
            if st.kind != "forin" or not st.exprs:
                continue
            # must contain assignments indexing the arr
            hit = False
            for n in walk_all(st):
                if n.kind == "assign":
                    for t in n.targets:
                        if t.kind == "index" and t.base.kind == "var" and getattr(t.base, "_binding", None) is arr_binding:
                            hit = True
            if not hit:
                continue
            call = st.exprs[0]
            if call.kind != "call" or len(st.exprs) != 1:
                continue
            if len(call.args) != 1 or call.args[0].kind != "table":
                continue
            pairs = []
            ok = True
            for en in call.args[0].entries:
                if en.key is not None or en.value.kind != "table" or len(en.value.entries) != 2:
                    ok = False
                    break
                vals = [e.value.value for e in en.value.entries if e.value.kind == "number"]
                if len(vals) != 2:
                    ok = False
                    break
                pairs.append(vals)
            if not ok or len(pairs) != 3:
                continue
            length = pairs[0][1]
            shift = pairs[1][1]
            return st, int(shift), int(length)
    return None


def _apply_unrotate(entries, shift, length):
    arr = list(entries)
    if len(arr) != length:
        # still apply on actual length if consistent-ish
        length = len(arr)
    def rev(a, b):
        while a < b:
            arr[a], arr[b] = arr[b], arr[a]
            a += 1
            b -= 1
    rev(0, length - 1)
    rev(0, shift - 1)
    rev(shift, length - 1)
    return arr


def _lookup_table(tbl):
    if tbl is None or tbl.kind != "table" or len(tbl.entries) < 50:
        return None
    out = {}
    for en in tbl.entries:
        if en.key is None or en.key.kind != "string" or len(en.key.value) != 1:
            return None
        if en.value.kind != "number":
            return None
        out[en.key.value] = int(en.value.value)
    return out


def _find_decode(root, arr_binding):
    """Find decode do-block referencing the array. Returns (stmt, Decoder) or (stmt, None)."""
    for blk in all_blocks(root):
        for st in blk.stmts:
            if st.kind != "do":
                continue
            # alias of arr inside?
            alias = None
            lookups = []
            has_arr_write = False
            for n in walk_all(st):
                if n.kind == "localdecl" and len(n.exprs) == 1 and n.exprs[0].kind == "var":
                    if getattr(n.exprs[0], "_binding", None) is arr_binding:
                        binds = getattr(n, "_bindings", None)
                        if binds:
                            alias = binds[0]
                if n.kind == "assign":
                    for t in n.targets:
                        if t.kind == "index" and t.base.kind == "var":
                            b = getattr(t.base, "_binding", None)
                            if b is arr_binding or (alias is not None and b is alias):
                                has_arr_write = True
            if not has_arr_write:
                continue
            # lookup locals at any level of the do block
            for n in walk_all(st):
                if n.kind == "localdecl":
                    for e in n.exprs:
                        lt = _lookup_table(e)
                        if lt is not None:
                            lookups.append(lt)
            if not lookups and alias is None:
                # decode block may index arr directly; still a decode block if it writes arr
                pass
            # prefixes: the mixed decoder branches on sub(data,1,1) compared
            # against 1-char strings in the first if/elseif chain that has
            # such comparisons. Either prefix may be "=" (the base64 one
            # often is), so do not exclude it; the '=' padding comparisons
            # live in nested chains inside the branches.
            prefixes = []
            for n in walk_all(st):
                if n.kind != "if":
                    continue
                conds = [n.cond] + [el.cond for el in n.elseifs]
                chain = []
                for c in conds:
                    if c.kind == "binop" and c.op == "==":
                        for a, b in ((c.left, c.right), (c.right, c.left)):
                            if a.kind == "var" and b.kind == "string" and len(b.value) == 1:
                                if b.value not in chain:
                                    chain.append(b.value)
                if chain:
                    prefixes = chain
                    break
            # mode heuristics
            nums = set()
            has_pow64 = False
            has_mul85 = False
            for n in walk_all(st):
                if n.kind == "number":
                    nums.add(int(n.value))
                if n.kind == "binop" and n.op == "^" and n.left.kind == "number" and n.left.value == 64:
                    has_pow64 = True
                if n.kind == "binop" and n.op == "*" and n.right.kind == "number" and n.right.value == 85:
                    has_mul85 = True
            if len(lookups) >= 2:
                big = max(lookups, key=len)
                small = min(lookups, key=len)
                p64 = prefixes[0] if len(prefixes) >= 1 else None
                p85 = prefixes[1] if len(prefixes) >= 2 else None
                return st, Decoder("mixed", small, big, p64, p85)
            if len(lookups) == 1:
                if has_mul85 and not has_pow64:
                    return st, Decoder("base85", lookup85=lookups[0])
                return st, Decoder("base64", lookup64=lookups[0])
            return st, Decoder("none")
    return None, None


def _wrapper_offset(fn_node, arr_binding):
    """fn is a function node: return offset C where body returns ARR[param +/- C]."""
    body = fn_node.body
    if len(body.stmts) != 1 or body.stmts[0].kind != "return":
        return None
    ret = body.stmts[0]
    if len(ret.exprs) != 1:
        return None
    e = ret.exprs[0]
    if e.kind != "index" or e.base.kind != "var" or getattr(e.base, "_binding", None) is not arr_binding:
        return None
    idx = e.index
    if idx.kind == "binop" and idx.op in ("+", "-"):
        # param + C or param - C (C const number)
        if idx.left.kind == "var" and idx.right.kind == "number":
            return idx.right.value if idx.op == "+" else -idx.right.value
        if idx.right.kind == "var" and idx.left.kind == "number":
            return idx.left.value if idx.op == "+" else None
    if idx.kind == "var":
        return 0.0
    return None


def _find_wrapper(root, arr_binding):
    """Find global wrapper function binding + its decl stmt(s)."""
    for blk in all_blocks(root):
        for st in blk.stmts:
            fn = None
            bind = None
            if st.kind == "localfunc":
                fn = st
                binds = getattr(st, "_bindings", None)
                bind = binds[0] if binds else None
            elif st.kind == "localdecl" and len(st.exprs) == 1 and st.exprs[0].kind == "function":
                if len(st.names) == 1:
                    fn = st.exprs[0]
                    binds = getattr(st, "_bindings", None)
                    bind = binds[0] if binds else None
            if fn is None or bind is None:
                continue
            off = _wrapper_offset(fn, arr_binding)
            if off is not None:
                return bind, st, off
    return None, None, None


def _numeric_eval(e, env, resolve_call):
    """Evaluate an expression made of numbers/vars/binops/calls. env: name->value.
    resolve_call(node) -> value or None. Returns float or None."""
    if e.kind == "number":
        return e.value
    if e.kind == "var":
        return env.get(e.name)
    if e.kind == "binop" and e.op in ("+", "-", "*", "/", "%", "^"):
        a = _numeric_eval(e.left, env, resolve_call)
        b = _numeric_eval(e.right, env, resolve_call)
        if a is None or b is None:
            return None
        try:
            from .lua_value import eval_binop
            return eval_binop(e.op, a, b)
        except Exception:
            return None
    if e.kind == "unop" and e.op == "-":
        a = _numeric_eval(e.expr, env, resolve_call)
        return -a if a is not None else None
    if e.kind == "call":
        return resolve_call(e)
    return None


def _local_wrapper_map(root, arr_binding, wrapper_binding, global_offset):
    """Map local-wrapper table bindings -> {key: function node}.
    Also collect their decl stmts. Returns (dict binding->({name: fn}, decl_stmt))."""
    result = {}
    for blk in all_blocks(root):
        for st in blk.stmts:
            if st.kind != "localdecl" or len(st.exprs) != 1:
                continue
            tbl = st.exprs[0]
            if tbl.kind != "table":
                continue
            entries = {}
            ok = True
            for en in tbl.entries:
                if en.key is None or en.key.kind != "string" or en.value.kind != "function":
                    ok = False
                    break
                entries[en.key.value.decode("latin-1")] = en.value
            if not ok or not entries:
                continue
            # each fn body must be return globalWrapper(...)
            good = True
            for fn in entries.values():
                b = fn.body
                if len(b.stmts) != 1 or b.stmts[0].kind != "return" or len(b.stmts[0].exprs) != 1:
                    good = False
                    break
                call = b.stmts[0].exprs[0]
                if call.kind != "call" or call.func.kind != "var" or getattr(call.func, "_binding", None) is not wrapper_binding:
                    good = False
                    break
            if good:
                binds = getattr(st, "_bindings", None)
                if binds:
                    result[binds[0]] = (entries, st)
    return result


def _call_target_index(call, arr_binding, wrapper_binding, global_offset, local_wrappers):
    """Given a call node, resolve to effective array index (1-based float) or None."""
    fn = call.func
    # global wrapper: W(number)
    if fn.kind == "var" and wrapper_binding is not None and getattr(fn, "_binding", None) is wrapper_binding:
        if len(call.args) != 1:
            return None
        v = _numeric_eval(fold_expr(clone(call.args[0])), {}, lambda e: _call_target_index(e, arr_binding, wrapper_binding, global_offset, local_wrappers))
        if v is None:
            return None
        return v + global_offset
    # local wrapper: LW.name(args...)
    if fn.kind == "index" and fn.base.kind == "var" and fn.index.kind == "string":
        b = getattr(fn.base, "_binding", None)
        if b in local_wrappers:
            entries, _decl = local_wrappers[b]
            key = fn.index.value.decode("latin-1")
            fnode = entries.get(key)
            if fnode is None:
                return None
            # bind params to folded numeric args
            env = {}
            for pname, aexpr in zip(fnode.params, call.args):
                v = _numeric_eval(fold_expr(clone(aexpr)), {}, lambda e: _call_target_index(e, arr_binding, wrapper_binding, global_offset, local_wrappers))
                if v is None:
                    return None
                env[pname] = v
            if len(call.args) != len(fnode.params):
                return None
            body = fnode.body
            if len(body.stmts) != 1 or body.stmts[0].kind != "return":
                return None
            ret = body.stmts[0].exprs[0]
            return _numeric_eval(ret, env, lambda e: _call_target_index(e, arr_binding, wrapper_binding, global_offset, local_wrappers))
    return None


def process_constarray_systems(root):
    changed = False
    # one system per analyze cycle to keep bindings fresh
    analyze(root)
    candidates = list(_find_arr_decl(root))
    for blk, decl, binding, raw_entries in candidates:
        # must have a wrapper referencing it (else it's just a plain table; generic pass handles)
        wbind, wdecl, woff = _find_wrapper(root, binding)
        if wbind is None:
            continue
        rot = _rotate_segments(root, binding)
        decode_stmt, decoder = _find_decode(root, binding)
        if rot is not None:
            _rstmt, shift, length = rot
            entries = _apply_unrotate(raw_entries, shift, length)
        else:
            rstmt = None
            entries = raw_entries
        # check for rotate loop presence but unparseable -> skip
        # (rotate loop writes arr and wasn't detected above)
        local_wrappers = _local_wrapper_map(root, binding, wbind, woff if woff is not None else 0.0)
        if woff is None:
            woff = 0.0
        system_stmts = {id(decl), id(wdecl)}
        if rot is not None:
            system_stmts.add(id(rot[0]))
        if decode_stmt is not None:
            system_stmts.add(id(decode_stmt))
        for _b, (_e, dstmt) in local_wrappers.items():
            system_stmts.add(id(dstmt))

        def entry_literal(idx_float):
            if idx_float is None:
                return None
            i = int(idx_float)
            if not (1 <= i <= len(entries)):
                return None
            lit = entries[i - 1]
            node = clone(lit)
            if node.kind == "string" and decoder is not None:
                node = N("string", value=decoder.decode(node.value))
            return node

        # Replace wrapper calls outside system statements.
        success = [True]

        def replacer(node):
            if id(node) in system_stmts:
                return None
            if node.kind == "call":
                idx = _call_target_index(node, binding, wbind, woff, local_wrappers)
                if idx is not None:
                    lit = entry_literal(idx)
                    if lit is not None:
                        changed_local[0] = True
                        return lit
                    success[0] = False
            return None

        changed_local = [False]
        # transform but skip subtrees that are system statements: do a custom walk
        _transform_excluding(root, system_stmts, replacer)
        if not changed_local[0]:
            continue
        # still references to arr outside system? references via wrapper calls replaced;
        # direct Index(arr, const) : replace those too
        def direct_replacer(node):
            if node.kind == "index" and node.base.kind == "var" and getattr(node.base, "_binding", None) is binding:
                iv = literal_value(fold_expr(clone(node.index)))
                if isinstance(iv, float):
                    # apply rotate already in entries; direct index is into rotated array
                    # (runtime unrotate happens before use) so index into effective entries
                    lit = entry_literal(iv)
                    if lit is not None:
                        return lit
            return None

        _transform_excluding(root, system_stmts, direct_replacer)
        # remove system statements if arr binding now unreferenced outside them
        remaining = [r for r in refs_to(root, binding)]
        # references inside system stmts themselves don't count
        def in_system(n):
            # crude: check node is within a system stmt subtree
            for blk2 in all_blocks(root):
                for st in blk2.stmts:
                    if id(st) in system_stmts:
                        for x in walk_all(st):
                            if x is n:
                                return True
            return False

        outside = [r for r in remaining if not in_system(r)]
        if outside:
            # arr still used (maybe non-const indexes); keep decl/wrappers but
            # calls were replaced. Don't remove.
            changed = True
            continue
        for blk2 in all_blocks(root):
            blk2.stmts = [s for s in blk2.stmts if id(s) not in system_stmts]
        changed = True
        break  # re-analyze next round (caller loops)
    return changed


def _transform_excluding(root, exclude_stmt_ids, fn):
    """Bottom-up transform skipping subtrees rooted at excluded statements."""
    def rec(node):
        if not isinstance(node, Node):
            return node
        if id(node) in exclude_stmt_ids and node.kind in (
                "localdecl", "localfunc", "do", "forin", "fornum", "assign", "callstmt"):
            return node
        for k, v in list(node.__dict__.items()):
            if k.startswith("_"):
                continue
            if isinstance(v, Node):
                node.__dict__[k] = rec(v)
            elif isinstance(v, list):
                node.__dict__[k] = [rec(x) if isinstance(x, Node) else x for x in v]
        r = fn(node)
        return node if r is None else r

    rec(root)


# --------------------------------------------------------------------------
# generic literal-table inlining
# --------------------------------------------------------------------------

def _table_entry_map(tbl):
    """Return dict key->literal node for positional/keyed literal tables, or None."""
    if tbl is None or tbl.kind != "table":
        return None
    out = {}
    pos = 0
    for en in tbl.entries:
        if en.key is None:
            pos += 1
            key = ("num", float(pos))
        elif en.key.kind == "number":
            key = ("num", en.key.value)
        elif en.key.kind == "string":
            key = ("str", en.key.value)
        else:
            return None
        if en.value.kind not in ("string", "number", "bool", "nil"):
            return None
        out[key] = en.value
    return out


def inline_constant_tables(root):
    changed = False
    analyze(root)
    for blk in all_blocks(root):
        for st in list(blk.stmts):
            if st.kind != "localdecl" or len(st.names) != 1 or len(st.exprs) != 1:
                continue
            emap = _table_entry_map(st.exprs[0])
            if emap is None:
                continue
            binds = getattr(st, "_bindings", None)
            if not binds:
                continue
            binding = binds[0]
            # no assignments to binding, no index writes to it
            if assignments_to(root, binding):
                continue
            mutated = False
            for n in walk_all(root):
                if n.kind == "assign":
                    for t in n.targets:
                        if t.kind == "index" and t.base.kind == "var" and getattr(t.base, "_binding", None) is binding:
                            mutated = True
                if n.kind == "compound" and n.target.kind == "index" and n.target.base.kind == "var" and getattr(n.target.base, "_binding", None) is binding:
                    mutated = True
            if mutated:
                continue
            replaced = [False]

            def rep(node):
                if node.kind == "index" and node.base.kind == "var" and getattr(node.base, "_binding", None) is binding:
                    iv = literal_value(node.index)
                    key = None
                    if isinstance(iv, float):
                        key = ("num", iv)
                    elif isinstance(iv, bytes):
                        key = ("str", iv)
                    if key is not None and key in emap:
                        replaced[0] = True
                        return clone(emap[key])
                return None

            transform(root, rep)
            if replaced[0]:
                changed = True
                # remove decl if no refs remain
                if not refs_to(root, binding):
                    if st in blk.stmts:
                        blk.stmts.remove(st)
                return changed  # re-analyze next outer iteration
    return changed
