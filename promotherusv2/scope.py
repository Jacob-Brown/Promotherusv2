"""Scope / binding analysis.

Attaches to every 'var' node: _binding (Binding or None for globals),
and to declarations: _bindings aligned with their names/params.
"""
from .nodes import walk


class Binding:
    _counter = 0

    def __init__(self, name, kind="local"):
        Binding._counter += 1
        self.id = Binding._counter
        self.name = name          # current (may be renamed)
        self.orig_name = name
        self.kind = kind          # local | param | for | localfunc
        self.decls = []           # nodes declaring it

    def __repr__(self):
        return f"<B{self.id}:{self.name}>"


class Scope:
    def __init__(self, parent=None):
        self.parent = parent
        self.names = {}

    def lookup(self, name):
        s = self
        while s is not None:
            if name in s.names:
                return s.names[name]
            s = s.parent
        return None

    def define(self, binding):
        self.names[binding.name] = binding


def analyze(root):
    """root may be a block (top) or any node. Returns root."""
    Binding._counter = 0
    scope = Scope()
    _block(scope, root if root.kind == "block" else _as_block(root), top=True)
    return root


def _as_block(node):
    return node


def _block(scope, blk, top=False):
    if blk is None:
        return
    for st in blk.stmts:
        _stmt(scope, st)


def _declare(scope, name, kind, decl_node):
    b = Binding(name, kind)
    b.decls.append(decl_node)
    scope.define(b)
    return b


def _function(scope, node, params, body, extra_binding=None):
    fs = Scope(scope)
    if extra_binding is not None:
        fs.define(extra_binding)
    binds = []
    for p in params:
        b = _declare(fs, p, "param", node)
        binds.append(b)
    node._param_bindings = binds
    _block(fs, body)


def _expr(scope, e):
    if e is None:
        return
    k = e.kind
    if k == "var":
        e._binding = scope.lookup(e.name)
        return
    if k == "function":
        _function(scope, e, e.params, e.body)
        return
    if k == "ifexpr":
        _expr(scope, e.cond)
        _expr(scope, e.then)
        for el in e.elseifs:
            _expr(scope, el.cond)
            _expr(scope, el.value)
        _expr(scope, e.else_)
        return
    # generic: recurse into child nodes
    for v in list(e.__dict__.values()):
        if hasattr(v, "kind"):
            _expr(scope, v)
        elif isinstance(v, list):
            for it in v:
                if hasattr(it, "kind"):
                    _expr(scope, it)


def _stmt(scope, st):
    k = st.kind
    if k == "localdecl":
        for e in st.exprs:
            _expr(scope, e)
        binds = []
        for nm in st.names:
            binds.append(_declare(scope, nm, "local", st))
        st._bindings = binds
    elif k == "localfunc":
        b = _declare(scope, st.name, "localfunc", st)
        st._bindings = [b]
        _function(scope, st, st.params, st.body, extra_binding=b)
    elif k == "funcdecl":
        # binding for the base name: resolve in current scope (may be global)
        st._binding = scope.lookup(st.name)
        _function(scope, st, st.params, st.body)
    elif k == "assign":
        # targets first? In Lua, RHS evaluated before bindings of RHS locals matter;
        # targets resolve in current scope.
        for t in st.targets:
            _target(scope, t)
        for e in st.exprs:
            _expr(scope, e)
    elif k == "compound":
        _target(scope, st.target)
        _expr(scope, st.expr)
    elif k == "callstmt":
        _expr(scope, st.expr)
    elif k == "return":
        for e in st.exprs:
            _expr(scope, e)
    elif k == "do":
        _block(Scope(scope), st.body)
    elif k == "while":
        _expr(scope, st.cond)
        _block(Scope(scope), st.body)
    elif k == "repeat":
        bs = Scope(scope)
        _block(bs, st.body)
        _expr(bs, st.cond)
    elif k == "if":
        _expr(scope, st.cond)
        _block(Scope(scope), st.body)
        for el in st.elseifs:
            _expr(scope, el.cond)
            _block(Scope(scope), el.body)
        if st.elsebody is not None:
            _block(Scope(scope), st.elsebody)
    elif k == "fornum":
        _expr(scope, st.init)
        _expr(scope, st.limit)
        _expr(scope, st.step)
        bs = Scope(scope)
        b = _declare(bs, st.var, "for", st)
        st._bindings = [b]
        _block(bs, st.body)
    elif k == "forin":
        for e in st.exprs:
            _expr(scope, e)
        bs = Scope(scope)
        binds = [_declare(bs, nm, "for", st) for nm in st.vars]
        st._bindings = binds
        _block(bs, st.body)
    elif k in ("break", "continue", "goto", "label"):
        pass
    else:
        # fallback generic
        for v in list(st.__dict__.values()):
            if hasattr(v, "kind"):
                if v.kind == "block":
                    _block(Scope(scope), v)
                else:
                    _expr(scope, v)
            elif isinstance(v, list):
                for it in v:
                    if hasattr(it, "kind"):
                        _expr(scope, it)


def _target(scope, t):
    if t.kind == "var":
        t._binding = scope.lookup(t.name)
    elif t.kind == "index":
        _expr(scope, t.base)
        _expr(scope, t.index)


def collect_bindings(root):
    """All Binding objects reachable from annotations."""
    seen = {}
    for n in walk_all(root):
        for attr in ("_binding", "_bindings", "_param_bindings"):
            v = getattr(n, attr, None)
            if v is None:
                continue
            if isinstance(v, list):
                for b in v:
                    seen[b.id] = b
            else:
                seen[v.id] = v
    return list(seen.values())
