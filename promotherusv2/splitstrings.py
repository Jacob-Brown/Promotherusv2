"""SplitStrings (strcat / table.concat / custom concat functions)."""
from .nodes import N, clone, transform, walk_all
from .scope import analyze
from .minieval import eval_function, Fail, LuaTable
from .fold import literal_value, _NOT_LITERAL


def _py_value(node):
    if node.kind == "table":
        return _literal_table_to_python(node)
    lv = literal_value(node)
    return None if lv is _NOT_LITERAL else lv


def _literal_table_to_python(tbl):
    if tbl.kind != "table":
        return None
    t = LuaTable()
    pos = 0
    for en in tbl.entries:
        if en.key is None:
            pos += 1
            lv = _py_value(en.value)
            if lv is _NOT_LITERAL or lv is None and en.value.kind != "nil":
                # _py_value returns None also for nil literal; distinguish:
                if en.value.kind != "nil":
                    return None
                continue
            if lv is not None:
                t[pos] = lv
        else:
            kv = literal_value(en.key)
            vv = _py_value(en.value)
            if kv is _NOT_LITERAL or vv is None and en.value.kind != "nil":
                return None
            if vv is not None:
                t[kv] = vv
    return t


def _concat_alias_bindings(root):
    """Bindings whose decl is `... = table.concat` (or global table.concat expr)."""
    aliases = set()
    for n in walk_all(root):
        if n.kind == "localdecl" and len(n.exprs) == 1:
            e = n.exprs[0]
            if e.kind == "index" and e.index.kind == "string" and e.index.value == b"concat" \
               and e.base.kind == "var" and e.base.name == "table" and getattr(e.base, "_binding", None) is None:
                for b in getattr(n, "_bindings", []) or []:
                    aliases.add(b.id)
    return aliases


def _is_table_concat_call(node, aliases):
    if node.kind != "call":
        return False
    f = node.func
    if f.kind == "var" and getattr(f, "_binding", None) is not None and f._binding.id in aliases:
        return True
    if f.kind == "index" and f.index.kind == "string" and f.index.value == b"concat" \
       and f.base.kind == "var" and f.base.name == "table" and getattr(f.base, "_binding", None) is None:
        return True
    return False


def _fn_for_binding(root, binding):
    for n in walk_all(root):
        if n.kind == "localfunc" and getattr(n, "_bindings", None) and binding in n._bindings:
            return n
        if n.kind == "localdecl":
            binds = getattr(n, "_bindings", []) or []
            for b, e in zip(binds, n.exprs):
                if b is binding and e.kind == "function":
                    return e
        if n.kind == "funcdecl" and getattr(n, "_binding", None) is binding:
            return n
    return None


def apply(root):
    analyze(root)
    aliases = _concat_alias_bindings(root)
    changed = [False]
    fn_cache = {}

    def replacer(node):
        if node.kind != "call" or not node.args:
            return None
        # table.concat({lits...} [, sep])
        if _is_table_concat_call(node, aliases):
            tbl = _literal_table_to_python(node.args[0]) if node.args[0].kind == "table" else None
            if tbl is not None:
                sep = b""
                ok = True
                if len(node.args) > 1:
                    sv = literal_value(node.args[1])
                    if isinstance(sv, bytes):
                        sep = sv
                    else:
                        ok = False
                if ok and all(isinstance(v, bytes) for k, v in tbl.items() if isinstance(k, float)):
                    parts = [tbl[k] for k in sorted(k for k in tbl if isinstance(k, float))]
                    changed[0] = True
                    return N("string", value=sep.join(parts))
            return None
        # custom concat function: callee is a local bound to a pure function literal
        f = node.func
        binding = getattr(f, "_binding", None) if f.kind == "var" else None
        if binding is None:
            return None
        if binding.id not in fn_cache:
            fn_cache[binding.id] = _fn_for_binding(root, binding)
        fn = fn_cache[binding.id]
        if fn is None:
            return None
        # args must be literal tables
        pyargs = []
        for a in node.args:
            if a.kind == "table":
                t = _literal_table_to_python(a)
                if t is None:
                    return None
                pyargs.append(t)
            else:
                lv = _py_value(a)
                if lv is _NOT_LITERAL:
                    return None
                pyargs.append(lv)
        try:
            vals = eval_function(fn, pyargs)
        except Fail:
            return None
        except Exception:
            return None
        if len(vals) == 1 and isinstance(vals[0], bytes):
            changed[0] = True
            return N("string", value=vals[0])
        return None

    transform(root, replacer)
    return changed[0]
