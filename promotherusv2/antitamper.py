"""AntiTamper sanity-check block removal + WatermarkCheck removal."""
from .nodes import walk_all
from .scope import analyze
from .util import all_blocks


def _has_empty_infinite_loop(node):
    for n in walk_all(node):
        if n.kind == "while" and n.cond.kind == "bool" and n.cond.value is True and not n.body.stmts:
            return True
    return False


def _sanity_fingerprint(do_stmt):
    # local string decls in the do body (top level)
    strings = {}
    for st in do_stmt.body.stmts:
        if st.kind == "localdecl":
            binds = getattr(st, "_bindings", []) or []
            for b, e in zip(binds, st.exprs):
                if e.kind == "string":
                    strings[b.id] = e.value
    if not strings:
        return False
    for n in walk_all(do_stmt):
        if n.kind == "binop" and n.op in ("~=", "=="):
            for a, b in ((n.left, n.right), (n.right, n.left)):
                if a.kind == "var" and b.kind == "string":
                    bind = getattr(a, "_binding", None)
                    if bind is not None and strings.get(bind.id) == b.value:
                        return True
    return False


def _is_antitamper(do_stmt):
    if not _has_empty_infinite_loop(do_stmt):
        return False
    # fingerprint A: "Tamper Detected!" string literal present
    for n in walk_all(do_stmt):
        if n.kind == "string" and b"Tamper" in n.value:
            return True
    # fingerprint B: sanity-check string comparison loop
    if _sanity_fingerprint(do_stmt):
        return True
    return False


def remove_antitamper(root):
    analyze(root)
    changed = False
    for blk in all_blocks(root):
        keep = []
        for st in blk.stmts:
            if st.kind == "do" and _is_antitamper(st):
                changed = True
                continue
            keep.append(st)
        blk.stmts = keep
    return changed


def _watermark_global(stmt):
    """Match: ("content"):gsub(".+", function(a) _WM = a end) as a statement.
    Returns (global_name, content_bytes) or None."""
    if stmt.kind != "callstmt":
        return None
    e = stmt.expr
    if e.kind != "methodcall" or e.name != "gsub":
        return None
    if e.base.kind != "string" or len(e.args) != 2:
        return None
    fn = e.args[1]
    if fn.kind != "function" or len(fn.params) != 1:
        return None
    if len(fn.body.stmts) != 1 or fn.body.stmts[0].kind != "assign":
        return None
    a = fn.body.stmts[0]
    if len(a.targets) != 1 or len(a.exprs) != 1:
        return None
    t = a.targets[0]
    if t.kind != "var" or getattr(t, "_binding", None) is not None:
        return None
    if a.exprs[0].kind != "var" or a.exprs[0].name != fn.params[0]:
        return None
    return t.name, e.base.value


def remove_watermark(root):
    analyze(root)
    changed = False
    # find watermark setter statements
    targets = {}  # name -> content
    for blk in all_blocks(root):
        for st in blk.stmts:
            wm = _watermark_global(st)
            if wm:
                targets[wm[0]] = wm[1]
    if not targets:
        return False
    for blk in all_blocks(root):
        keep = []
        for st in blk.stmts:
            wm = _watermark_global(st)
            if wm:
                changed = True
                continue
            if st.kind == "if" and not st.elseifs and st.elsebody is None and len(st.body.stmts) == 1 \
               and st.body.stmts[0].kind == "return" and not st.body.stmts[0].exprs:
                c = st.cond
                if c.kind == "binop" and c.op == "~=":
                    for a, b in ((c.left, c.right), (c.right, c.left)):
                        if a.kind == "var" and getattr(a, "_binding", None) is None \
                           and a.name in targets and b.kind == "string" and b.value == targets[a.name]:
                            changed = True
                            st = None
                            break
                if st is None:
                    continue
            keep.append(st)
        blk.stmts = keep
    return changed


def apply(root):
    c1 = remove_antitamper(root)
    c2 = remove_watermark(root)
    return c1 or c2
