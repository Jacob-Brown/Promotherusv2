"""Shared helpers for passes."""
from .nodes import walk, walk_all, N


def all_blocks(root):
    return [n for n in walk_all(root) if n.kind == "block"]


def find_block_containing(root, stmt):
    for blk in all_blocks(root):
        if stmt in blk.stmts:
            return blk
    return None


def remove_stmt(root, stmt):
    blk = find_block_containing(root, stmt)
    if blk is not None:
        blk.stmts.remove(stmt)
        return True
    return False


def binding_of(varnode):
    return getattr(varnode, "_binding", None)


def refs_to(root, binding):
    out = []
    for n in walk_all(root):
        if n.kind == "var" and getattr(n, "_binding", None) is binding:
            out.append(n)
    return out


def assignments_to(root, binding):
    """Assignment/compound/local targets bound to binding (excluding the decl)."""
    out = []
    for n in walk_all(root):
        if n.kind == "assign":
            for t in n.targets:
                if t.kind == "var" and getattr(t, "_binding", None) is binding:
                    out.append(n)
        elif n.kind == "compound":
            if n.target.kind == "var" and getattr(n.target, "_binding", None) is binding:
                out.append(n)
    return out


def is_var(node, binding=None, name=None):
    if node is None or node.kind != "var":
        return False
    if binding is not None:
        return getattr(node, "_binding", None) is binding
    if name is not None:
        return node.name == name
    return True


def const_number(node):
    if node is not None and node.kind == "number":
        return node.value
    return None


def const_string(node):
    if node is not None and node.kind == "string":
        return node.value
    return None


def literal_entry_value(entry):
    v = entry.value
    if v.kind in ("string", "number", "bool", "nil"):
        return v
    return None


def decl_binding(decl, idx=0):
    binds = getattr(decl, "_bindings", None)
    if binds and idx < len(binds):
        return binds[idx]
    return None


def func_bindings(node):
    return getattr(node, "_param_bindings", None) or getattr(node, "_bindings", None)
