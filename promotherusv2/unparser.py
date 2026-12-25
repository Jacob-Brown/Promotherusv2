"""Pretty-printer for the AST (Lua 5.1-compatible output)."""
from .nodes import Node
from .lua_value import fmt_number, is_ident, KEYWORDS

BINPRI = {
    "or": 1, "and": 2,
    "<": 3, ">": 3, "<=": 3, ">=": 3, "~=": 3, "==": 3,
    "|": 4, "~": 5, "&": 6,
    "..": 7, "+": 8, "-": 8, "*": 9, "%": 9, "/": 9,
}
# precedence of ^ is 10 (binds tighter than unary operand in Lua: -x^2 == -(x^2))


def escape_string(b):
    out = ['"']
    for ch in b:
        if ch == 34:
            out.append('\\"')
        elif ch == 92:
            out.append("\\\\")
        elif ch == 10:
            out.append("\\n")
        elif ch == 13:
            out.append("\\r")
        elif ch == 9:
            out.append("\\t")
        elif 32 <= ch < 127:
            out.append(chr(ch))
        else:
            out.append(f"\\{ch:03d}")
    out.append('"')
    return "".join(out)


class Unparser:
    def __init__(self, indent="    "):
        self.indent = indent

    def unparse(self, root):
        lines = []
        body = root if root.kind == "block" else None
        if body is not None:
            self._block(body, 0, lines)
        else:
            lines.append(self._expr(root, 0))
        return "\n".join(lines) + "\n"

    # -- blocks / statements --
    def _block(self, blk, level, lines):
        for idx, st in enumerate(blk.stmts):
            if idx > 0:
                tmp = []
                self._stmt(st, level, tmp)
                if tmp and tmp[0].lstrip().startswith("("):
                    lines.append(self.indent * level + ";")
                lines.extend(tmp)
            else:
                self._stmt(st, level, lines)

    def _body_lines(self, blk, level):
        lines = []
        self._block(blk, level, lines)
        return lines

    def _stmt(self, st, level, lines):
        pad = self.indent * level
        k = st.kind
        if k == "localdecl":
            s = pad + "local " + ", ".join(st.names)
            if st.exprs:
                s += " = " + self._exprlist(st.exprs)
            lines.append(s)
        elif k == "localfunc":
            lines.append(pad + f"local function {st.name}({self._params(st)})")
            self._block(st.body, level + 1, lines)
            lines.append(pad + "end")
        elif k == "funcdecl":
            tgt = st.name + "".join("." + i for i in st.indices)
            if getattr(st, "method", None):
                tgt += ":" + st.method
            lines.append(pad + f"function {tgt}({self._params(st)})")
            self._block(st.body, level + 1, lines)
            lines.append(pad + "end")
        elif k == "assign":
            lhs = ", ".join(self._target(t) for t in st.targets)
            lines.append(pad + lhs + " = " + self._exprlist(st.exprs))
        elif k == "compound":
            lines.append(pad + self._target(st.target) + " " + st.op + "= " + self._expr(st.expr, 0))
        elif k == "callstmt":
            lines.append(pad + self._expr(st.expr, 0))
        elif k == "return":
            if st.exprs:
                lines.append(pad + "return " + self._exprlist(st.exprs))
            else:
                lines.append(pad + "return")
        elif k == "break":
            lines.append(pad + "break")
        elif k == "continue":
            lines.append(pad + "continue")
        elif k == "goto":
            lines.append(pad + "goto " + st.label)
        elif k == "label":
            lines.append(pad + "::" + st.label + "::")
        elif k == "do":
            lines.append(pad + "do")
            self._block(st.body, level + 1, lines)
            lines.append(pad + "end")
        elif k == "while":
            lines.append(pad + "while " + self._expr(st.cond, 0) + " do")
            self._block(st.body, level + 1, lines)
            lines.append(pad + "end")
        elif k == "repeat":
            lines.append(pad + "repeat")
            self._block(st.body, level + 1, lines)
            lines.append(pad + "until " + self._expr(st.cond, 0))
        elif k == "if":
            lines.append(pad + "if " + self._expr(st.cond, 0) + " then")
            self._block(st.body, level + 1, lines)
            for el in st.elseifs:
                lines.append(pad + "elseif " + self._expr(el.cond, 0) + " then")
                self._block(el.body, level + 1, lines)
            if st.elsebody is not None:
                lines.append(pad + "else")
                self._block(st.elsebody, level + 1, lines)
            lines.append(pad + "end")
        elif k == "fornum":
            step = "" if (st.step.kind == "number" and st.step.value == 1.0) else ", " + self._expr(st.step, 0)
            lines.append(pad + f"for {st.var} = {self._expr(st.init,0)}, {self._expr(st.limit,0)}{step} do")
            self._block(st.body, level + 1, lines)
            lines.append(pad + "end")
        elif k == "forin":
            lines.append(pad + "for " + ", ".join(st.vars) + " in " + self._exprlist(st.exprs) + " do")
            self._block(st.body, level + 1, lines)
            lines.append(pad + "end")
        else:
            raise ValueError(f"cannot unparse statement kind {k}")

    def _params(self, node):
        ps = list(node.params)
        if getattr(node, "vararg", False):
            ps.append("...")
        return ", ".join(ps)

    def _target(self, t):
        if t.kind == "var":
            return t.name
        if t.kind == "index":
            return self._expr(t, 0)
        return self._expr(t, 0)

    def _exprlist(self, exprs):
        return ", ".join(self._expr(e, 0) for e in exprs)

    # -- expressions: ctx = minimum precedence required --
    def _expr(self, e, ctx):
        k = e.kind
        if k == "nil":
            s = "nil"
        elif k == "bool":
            s = "true" if e.value else "false"
        elif k == "number":
            # negative numbers need parens in some positions handled by fmt; wrap if ctx high
            s = fmt_number(e.value)
            if e.value < 0 and ctx > 8:
                s = "(" + s + ")"
            return s
        elif k == "string":
            s = escape_string(e.value)
        elif k == "var":
            s = e.name
        elif k == "vararg":
            s = "..."
        elif k == "index":
            base = self._expr(e.base, 11)
            # function literal / table as base is fine
            idx = e.index
            if getattr(e, "named", False) and idx.kind == "string":
                nm = idx.value.decode("latin-1")
                if is_ident(nm) and nm not in KEYWORDS:
                    s = base + "." + nm
                    return self._maybe_paren(e, s, ctx)
            s = base + "[" + self._expr(idx, 0) + "]"
        elif k == "call":
            fn = self._expr(e.func, 11)
            if e.func.kind == "function" and not fn.startswith("("):
                fn = "(" + fn + ")"
            s = fn + "(" + self._exprlist(e.args) + ")"
        elif k == "methodcall":
            base = self._expr(e.base, 11)
            if e.base.kind == "function" and not base.startswith("("):
                base = "(" + base + ")"
            s = base + ":" + e.name + "(" + self._exprlist(e.args) + ")"
        elif k == "function":
            head = "function(" + self._params(e) + ")"
            # function literal as expression: inline block with indent relative to current?
            # We render multi-line using a sub-unparser with base indent derived from ctx is hard;
            # use compact multi-line rendering: statements indented 4 relative to column 0.
            lines = []
            self._block(e.body, 1, lines)
            if lines:
                s = head + "\n" + "\n".join(lines) + "\nend"
            else:
                s = head + " end"
            # NOTE: indentation of following code is not perfect but valid.
            return self._maybe_paren(e, s, ctx)
        elif k == "table":
            parts = []
            for en in e.entries:
                if en.key is None:
                    parts.append(self._expr(en.value, 0))
                elif getattr(en, "named", False) and en.key.kind == "string":
                    nm = en.key.value.decode("latin-1")
                    if is_ident(nm) and nm not in KEYWORDS:
                        parts.append(nm + "=" + self._expr(en.value, 0))
                    else:
                        parts.append("[" + self._expr(en.key, 0) + "]=" + self._expr(en.value, 0))
                else:
                    parts.append("[" + self._expr(en.key, 0) + "]=" + self._expr(en.value, 0))
            s = "{" + ", ".join(parts) + "}"
        elif k == "binop":
            pri = BINPRI.get(e.op, 8)
            if e.op == "^":
                pri = 10
            if e.op == "..":
                left = self._expr(e.left, pri + 1)
                right = self._expr(e.right, pri)
            elif e.op == "^":
                left = self._expr(e.left, pri + 1)
                right = self._expr(e.right, pri - 1)
            else:
                # left assoc
                left = self._expr(e.left, pri)
                right = self._expr(e.right, pri + 1)
            s = left + " " + e.op + " " + right
            return self._maybe_paren(e, s, ctx, pri)
        elif k == "unop":
            if e.op == "not":
                s = "not " + self._expr(e.expr, 8)
            elif e.op == "#":
                s = "#" + self._expr(e.expr, 11)
            elif e.op == "-":
                s = "-" + self._expr(e.expr, 9)
            else:
                s = e.op + self._expr(e.expr, 11)
            return self._maybe_paren(e, s, ctx, 8)
        elif k == "ifexpr":
            s = "if " + self._expr(e.cond, 0) + " then " + self._expr(e.then, 0)
            for el in e.elseifs:
                s += " elseif " + self._expr(el.cond, 0) + " then " + self._expr(el.value, 0)
            s += " else " + self._expr(e.else_, 0) + " end"
        elif k == "pack":
            # internal pseudo-expression: should have been resolved; fall back to table
            elems = []
            for x in e.elems:
                elems.append(self._expr(x, 0))
            s = "{" + ", ".join(elems) + "}"
        elif k == "expand":
            s = self._expr(e.expr, 0)
        else:
            raise ValueError(f"cannot unparse expression kind {k}")
        return self._maybe_paren(e, s, ctx)

    def _maybe_paren(self, e, s, ctx, pri=99):
        if getattr(e, "paren", False):
            return "(" + s + ")"
        return s


def unparse(root):
    return Unparser().unparse(root)
