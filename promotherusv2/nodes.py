"""AST node representation and generic tree helpers."""
import copy


class Node:
    __slots__ = ("kind", "__dict__")

    def __init__(self, kind, **kw):
        self.kind = kind
        self.__dict__.update(kw)

    def __repr__(self):
        parts = []
        for k, v in self.__dict__.items():
            if k.startswith("_"):
                continue
            parts.append(f"{k}={v!r}")
        return f"<{self.kind} {' '.join(parts)}>"


def N(kind, **kw):
    return Node(kind, **kw)


# ---- constructors -------------------------------------------------------

def block(stmts=None):
    return N("block", stmts=list(stmts or []))


def var(name, global_=False):
    n = N("var", name=name)
    if global_:
        n._global = True
    return n


def num(value):
    return N("number", value=float(value))


def string(value):
    if isinstance(value, str):
        value = value.encode("latin-1", "replace")
    return N("string", value=value)


def boolean(value):
    return N("bool", value=bool(value))


def nil():
    return N("nil")


def clone(node):
    """Deep copy a node, dropping transient annotations."""
    if node is None:
        return None

    def strip(o):
        if isinstance(o, Node):
            nd = Node(o.kind)
            for k, v in o.__dict__.items():
                if k.startswith("_"):
                    continue
                nd.__dict__[k] = strip(v)
            return nd
        if isinstance(o, list):
            return [strip(x) for x in o]
        if isinstance(o, tuple):
            return tuple(strip(x) for x in o)
        if isinstance(o, dict):
            return {k: strip(v) for k, v in o.items()}
        return o

    return strip(node)


# ---- generic traversal --------------------------------------------------

def iter_children(node):
    """Yield (key, index_or_None, child) for every child node."""
    if not isinstance(node, Node):
        return
    for k, v in list(node.__dict__.items()):
        if k.startswith("_"):
            continue
        if isinstance(v, Node):
            yield (k, None, v)
        elif isinstance(v, list):
            for i, item in enumerate(v):
                if isinstance(item, Node):
                    yield (k, i, item)
                elif isinstance(item, tuple):
                    for j, sub in enumerate(item):
                        if isinstance(sub, Node):
                            yield ((k, i, j), j, sub)


def walk(node, fn):
    """Pre-order walk calling fn(child); fn may return False to skip subtree."""
    if not isinstance(node, Node):
        return
    if fn(node) is False:
        return
    for _k, _i, ch in list(iter_children(node)):
        walk(ch, fn)


def walk_all(root):
    out = []
    walk(root, out.append)
    return out


def transform(node, fn):
    """Bottom-up replacement: fn(node) -> replacement node or None (keep)."""
    if not isinstance(node, Node):
        return node
    # recurse first
    for k, v in list(node.__dict__.items()):
        if k.startswith("_"):
            continue
        if isinstance(v, Node):
            node.__dict__[k] = transform(v, fn)
        elif isinstance(v, list):
            node.__dict__[k] = [transform(x, fn) if isinstance(x, Node) else x for x in v]
    r = fn(node)
    return node if r is None else r


def_stmt_kinds_top = {
    "block", "localdecl", "localfunc", "funcdecl", "assign", "compound",
    "callstmt", "return", "break", "continue", "goto", "label", "do",
    "while", "repeat", "if", "fornum", "forin",
}
