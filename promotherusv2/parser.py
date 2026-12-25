"""Recursive-descent Lua parser producing nodes.Node trees."""
from .nodes import N, block as mkblock, var as mkvar, num
from .lexer import tokenize

_BINPRI = {
    "or": (1, 1), "and": (2, 2),
    "<": (3, 3), ">": (3, 3), "<=": (3, 3), ">=": (3, 3), "~=": (3, 3), "==": (3, 3),
    "|": (4, 4), "~": (5, 5), "&": (6, 6),
    "..": (8, 7),
    "+": (10, 10), "-": (10, 10),
    "*": (11, 11), "%": (11, 11), "/": (11, 11),
    "^": (14, 13),
}
_UNARYPRI = 12

_BLOCK_END = {"end", "else", "elseif", "until", "eof"}


class ParseError(Exception):
    pass


class Parser:
    def __init__(self, src):
        self.tokens = tokenize(src)
        self.i = 0

    # -- token helpers --
    def peek(self, k=0):
        j = min(self.i + k, len(self.tokens) - 1)
        return self.tokens[j]

    def next(self):
        t = self.tokens[self.i]
        if self.i < len(self.tokens) - 1:
            self.i += 1
        return t

    def at(self, val):
        return self.peek().value == val and self.peek().type in ("keyword", "symbol")

    def accept(self, val):
        if self.at(val):
            self.next()
            return True
        return False

    def expect(self, val):
        if not self.accept(val):
            t = self.peek()
            raise ParseError(f"expected {val!r}, got {t.value!r} at offset {t.pos}")

    def at_name(self):
        return self.peek().type == "name"

    def expect_name(self):
        t = self.peek()
        if t.type != "name":
            raise ParseError(f"expected name, got {t.value!r} at offset {t.pos}")
        self.next()
        return t.value

    # -- entry --
    def parse(self):
        blk = self.parse_block(top=True)
        if self.peek().type != "eof":
            t = self.peek()
            raise ParseError(f"unexpected trailing token {t.value!r} at offset {t.pos}")
        return blk

    def parse_block(self, top=False):
        stmts = []
        while True:
            t = self.peek()
            if t.type == "eof":
                break
            if t.type == "keyword" and t.value in _BLOCK_END:
                break
            if t.value == ";":
                self.next()
                continue
            if t.value == "return":
                self.next()
                exprs = []
                nt = self.peek()
                if not (nt.value == ";" or (nt.type == "keyword" and nt.value in _BLOCK_END) or nt.type == "eof"):
                    exprs = self.parse_exprlist()
                stmts.append(N("return", exprs=exprs))
                self.accept(";")
                break
            st = self.parse_statement()
            if st is not None:
                stmts.append(st)
            self.accept(";")
        return mkblock(stmts)

    def skip_type_annotation(self):
        # Luau: skip a (rough) type after ':' — identifiers, dots, generics {...<...>}, unions |
        depth = 0
        while True:
            t = self.peek()
            if t.type == "eof":
                return
            v = t.value
            if depth == 0 and v in ("=", ",", ")", "\n"):
                return
            if v in ("<", "{", "(", "["):
                depth += 1
            elif v in (">", "}", ")", "]"):
                if depth == 0:
                    return
                depth -= 1
            elif depth == 0 and v in (";",):
                return
            self.next()

    def parse_statement(self):
        t = self.peek()
        v = t.value
        if t.type == "keyword":
            if v == "do":
                self.next()
                body = self.parse_block()
                self.expect("end")
                return N("do", body=body)
            if v == "while":
                self.next()
                cond = self.parse_expr()
                self.expect("do")
                body = self.parse_block()
                self.expect("end")
                return N("while", cond=cond, body=body)
            if v == "repeat":
                self.next()
                body = self.parse_block()
                self.expect("until")
                cond = self.parse_expr()
                return N("repeat", cond=cond, body=body)
            if v == "if":
                return self.parse_if()
            if v == "for":
                return self.parse_for()
            if v == "function":
                return self.parse_funcdecl()
            if v == "local":
                return self.parse_local()
            if v == "break":
                self.next()
                return N("break")
            if v == "continue":
                self.next()
                return N("continue")
            if v == "goto":
                self.next()
                return N("goto", label=self.expect_name())
            raise ParseError(f"unexpected keyword {v!r} at offset {t.pos}")
        if v == "::":
            self.next()
            label = self.expect_name()
            self.expect("::")
            return N("label", label=label)
        # expression statement: assignment / call / compound
        return self.parse_expr_statement()

    def parse_if(self):
        self.expect("if")
        cond = self.parse_expr()
        self.expect("then")
        body = self.parse_block()
        elseifs = []
        while self.at("elseif"):
            self.next()
            c = self.parse_expr()
            self.expect("then")
            b = self.parse_block()
            elseifs.append(N("elseif", cond=c, body=b))
        elsebody = None
        if self.at("else"):
            self.next()
            elsebody = self.parse_block()
        self.expect("end")
        return N("if", cond=cond, body=body, elseifs=elseifs, elsebody=elsebody)

    def parse_for(self):
        self.expect("for")
        first = self.expect_name()
        if self.accept(":"):
            self.skip_type_annotation()
        if self.at("="):
            self.next()
            init = self.parse_expr()
            self.expect(",")
            limit = self.parse_expr()
            step = None
            if self.accept(","):
                step = self.parse_expr()
            if step is None:
                step = num(1.0)
            self.expect("do")
            body = self.parse_block()
            self.expect("end")
            return N("fornum", var=first, init=init, limit=limit, step=step, body=body)
        names = [first]
        while self.accept(","):
            nm = self.expect_name()
            if self.accept(":"):
                self.skip_type_annotation()
            names.append(nm)
        self.expect("in")
        exprs = self.parse_exprlist()
        self.expect("do")
        body = self.parse_block()
        self.expect("end")
        return N("forin", vars=names, exprs=exprs, body=body)

    def parse_func_params(self):
        self.expect("(")
        params = []
        vararg = False
        if not self.at(")"):
            while True:
                if self.at("..."):
                    self.next()
                    vararg = True
                    break
                nm = self.expect_name()
                if self.accept(":"):
                    self.skip_type_annotation()
                params.append(nm)
                if not self.accept(","):
                    break
                if self.at("..."):
                    self.next()
                    vararg = True
                    break
        self.expect(")")
        if self.accept(":"):  # Luau return type
            self.skip_type_annotation()
        return params, vararg

    def parse_function_body(self):
        body = self.parse_block()
        self.expect("end")
        return body

    def parse_funcdecl(self):
        self.expect("function")
        name = self.expect_name()
        indices = []
        method = None
        while self.accept("."):
            indices.append(self.expect_name())
        if self.accept(":"):
            method = self.expect_name()
        params, vararg = self.parse_func_params()
        if method is not None:
            params = ["self"] + params
        body = self.parse_function_body()
        return N("funcdecl", name=name, indices=indices, method=method,
                 params=params, vararg=vararg, body=body)

    def parse_local(self):
        self.expect("local")
        if self.at("function"):
            self.next()
            name = self.expect_name()
            params, vararg = self.parse_func_params()
            body = self.parse_function_body()
            return N("localfunc", name=name, params=params, vararg=vararg, body=body)
        names = []
        while True:
            nm = self.expect_name()
            if self.accept(":"):
                self.skip_type_annotation()
            names.append(nm)
            if not self.accept(","):
                break
        exprs = []
        if self.accept("="):
            exprs = self.parse_exprlist()
        return N("localdecl", names=names, exprs=exprs)

    def parse_expr_statement(self):
        # Parse a primary expr; if followed by , or = it's an assignment list.
        first = self.parse_suffixed_expr()
        if self.peek().value in (",", "=") or self.peek().value in ("+=", "-=", "*=", "/=", "%=", "^=", "..="):
            op = self.peek().value
            if op in ("+=", "-=", "*=", "/=", "%=", "^=", "..="):
                self.next()
                rhs = self.parse_expr()
                return N("compound", op=op[:-1], target=first, expr=rhs)
            targets = [self.to_target(first)]
            while self.accept(","):
                targets.append(self.to_target(self.parse_suffixed_expr()))
            self.expect("=")
            exprs = self.parse_exprlist()
            return N("assign", targets=targets, exprs=exprs)
        # must be a call
        if first.kind in ("call", "methodcall"):
            return N("callstmt", expr=first)
        t = self.peek()
        raise ParseError(f"expected assignment or call, got {t.value!r} at offset {t.pos}")

    def to_target(self, node):
        if node.kind == "var":
            return node
        if node.kind == "index":
            return node
        raise ParseError(f"invalid assignment target kind {node.kind}")

    # -- expressions --
    def parse_exprlist(self):
        exprs = [self.parse_expr()]
        while self.accept(","):
            exprs.append(self.parse_expr())
        return exprs

    def parse_expr(self, minpri=0):
        # Luau if-expression
        if self.at("if") and self.peek().type == "keyword":
            return self.parse_if_expr()
        t = self.peek()
        if t.value in ("-", "not", "#", "~"):
            op = t.value
            self.next()
            operand = self.parse_expr(_UNARYPRI)
            node = N("unop", op=op, expr=operand)
        else:
            node = self.parse_simple_expr()
        while True:
            t = self.peek()
            op = t.value
            if t.type not in ("keyword", "symbol") or op not in _BINPRI:
                break
            lpri, rpri = _BINPRI[op]
            if lpri <= minpri:
                break
            self.next()
            rhs = self.parse_expr(rpri)
            node = N("binop", op=op, left=node, right=rhs)
        return node

    def parse_if_expr(self):
        self.expect("if")
        cond = self.parse_expr()
        self.expect("then")
        then = self.parse_expr()
        elseifs = []
        while self.at("elseif"):
            self.next()
            c = self.parse_expr()
            self.expect("then")
            val = self.parse_expr()
            elseifs.append(N("elseif", cond=c, value=val))
        self.expect("else")
        els = self.parse_expr()
        return N("ifexpr", cond=cond, then=then, elseifs=elseifs, else_=els)

    def parse_simple_expr(self):
        t = self.peek()
        v = t.value
        if v == "nil":
            self.next()
            return N("nil")
        if v == "true":
            self.next()
            return N("bool", value=True)
        if v == "false":
            self.next()
            return N("bool", value=False)
        if v == "...":
            self.next()
            return N("vararg")
        if t.type == "number":
            self.next()
            return N("number", value=t.value)
        if t.type == "string":
            self.next()
            return N("string", value=t.value)
        if v == "function":
            self.next()
            params, vararg = self.parse_func_params()
            body = self.parse_function_body()
            node = N("function", params=params, vararg=vararg, body=body)
            return self._apply_suffixes(node)
        if v == "{":
            return self.parse_table()
        if v == "if":
            return self.parse_if_expr()
        return self.parse_suffixed_expr()

    def _apply_suffixes(self, node):
        while True:
            if self.at("."):
                self.next()
                nm = self.expect_name()
                node = N("index", base=node, index=N("string", value=nm.encode()), named=True)
            elif self.at("["):
                self.next()
                idx = self.parse_expr()
                self.expect("]")
                node = N("index", base=node, index=idx)
            elif self.at(":"):
                self.next()
                nm = self.expect_name()
                args = self.parse_call_args()
                node = N("methodcall", base=node, name=nm, args=args)
            elif self.at("(") or self.peek().type == "string" or self.at("{"):
                args = self.parse_call_args()
                node = N("call", func=node, args=args)
            else:
                break
        return node

    def parse_table(self):
        self.expect("{")
        entries = []
        if not self.at("}"):
            while True:
                if self.at("["):
                    self.next()
                    key = self.parse_expr()
                    self.expect("]")
                    self.expect("=")
                    val = self.parse_expr()
                    entries.append(N("entry", key=key, value=val))
                elif self.at_name() and self.peek(1).value == "=":
                    nm = self.next().value
                    self.next()  # =
                    val = self.parse_expr()
                    entries.append(N("entry", key=N("string", value=nm.encode()), value=val, named=True))
                else:
                    val = self.parse_expr()
                    entries.append(N("entry", key=None, value=val))
                if not (self.accept(",") or self.accept(";")):
                    break
                if self.at("}"):
                    break
        self.expect("}")
        return N("table", entries=entries)

    def parse_suffixed_expr(self):
        t = self.peek()
        if t.value == "(":
            self.next()
            inner = self.parse_expr()
            self.expect(")")
            inner.paren = True
            node = inner
        elif t.type == "name":
            self.next()
            node = mkvar(t.value)
        elif t.type == "keyword" and t.value == "function":
            # handled by simple expr but be safe
            self.next()
            params, vararg = self.parse_func_params()
            body = self.parse_function_body()
            node = N("function", params=params, vararg=vararg, body=body)
        else:
            raise ParseError(f"expected expression, got {t.value!r} at offset {t.pos}")
        return self._apply_suffixes(node)

    def parse_call_args(self):
        t = self.peek()
        if t.value == "(":
            self.next()
            args = []
            if not self.at(")"):
                args = self.parse_exprlist()
            self.expect(")")
            return args
        if t.type == "string":
            self.next()
            return [N("string", value=t.value)]
        if t.value == "{":
            return [self.parse_table()]
        raise ParseError(f"expected call arguments at offset {t.pos}")


def parse(src):
    if isinstance(src, bytes):
        src = src.decode("latin-1")
    return Parser(src).parse()
