"""Lua (5.1 + common Luau extensions) tokenizer.

String literal values are stored as bytes (Lua strings are byte strings).
"""
import re

KEYWORDS = {
    "and", "break", "do", "else", "elseif", "end", "false", "for",
    "function", "goto", "if", "in", "local", "nil", "not", "or",
    "repeat", "return", "then", "true", "until", "while", "continue",
}

_TOKEN_SPEC = [
    ("ws", r"[ \t\r\n\f\v]+"),
    ("longcomment", r"--\[(=*)\["),
    ("comment", r"--[^\n]*"),
]

_ESCAPES = {
    "a": 7, "b": 8, "f": 12, "n": 10, "r": 13, "t": 9, "v": 11,
    "\\": 92, '"': 34, "'": 39,
}


class LexError(Exception):
    pass


class Token:
    __slots__ = ("type", "value", "pos")

    def __init__(self, type_, value, pos):
        self.type = type_
        self.value = value
        self.pos = pos

    def __repr__(self):
        return f"<{self.type} {self.value!r}>"


def _long_bracket_level(src, i):
    # src[i] == '[' ; returns (level, index_after_opening) or None
    j = i + 1
    lvl = 0
    while j < len(src) and src[j] == "=":
        lvl += 1
        j += 1
    if j < len(src) and src[j] == "[":
        return lvl, j + 1
    return None


def _read_long_string(src, i):
    r = _long_bracket_level(src, i)
    if r is None:
        return None
    lvl, start = r
    close = "]" + "=" * lvl + "]"
    end = src.find(close, start)
    if end < 0:
        raise LexError("unterminated long string")
    content = src[start:end]
    if content.startswith("\n"):
        content = content[1:]
    elif content.startswith("\r\n"):
        content = content[2:]
    return content.encode("latin-1", "replace"), end + len(close)


def _read_quoted(src, i):
    quote = src[i]
    i += 1
    out = bytearray()
    n = len(src)
    while i < n:
        c = src[i]
        if c == quote:
            return bytes(out), i + 1
        if c == "\n":
            raise LexError("unterminated string (newline in quoted string)")
        if c == "\\":
            i += 1
            if i >= n:
                break
            e = src[i]
            if e in _ESCAPES:
                out.append(_ESCAPES[e])
                i += 1
            elif e == "\n":
                out.append(10)
                i += 1
            elif e == "\r":
                out.append(10)
                i += 1
                if i < n and src[i] == "\n":
                    i += 1
            elif e == "z":
                i += 1
                while i < n and src[i] in " \t\r\n\f\v":
                    i += 1
            elif e == "x" and i + 2 < n + 1 and all(ch in "0123456789abcdefABCDEF" for ch in src[i+1:i+3]):
                out.append(int(src[i+1:i+3], 16))
                i += 3
            elif e == "u" and i + 1 < n and src[i+1] == "{":
                j = src.find("}", i + 2)
                if j < 0:
                    raise LexError("bad \\u escape")
                out.extend(chr(int(src[i+2:j] or "0", 16)).encode("utf-8"))
                i = j + 1
            elif e.isdigit():
                j = i
                digits = ""
                while j < n and src[j].isdigit() and len(digits) < 3:
                    digits += src[j]
                    j += 1
                out.append(int(digits) & 0xFF)
                i = j
            else:
                out.extend(e.encode("latin-1", "replace"))
                i += 1
        else:
            out.extend(c.encode("latin-1", "replace"))
            i += 1
    raise LexError("unterminated string")


_NUM_RE = re.compile(r"""
    0[xX][0-9a-fA-F_]*(?:\.[0-9a-fA-F_]*)?(?:[pP][+-]?[0-9_]+)?
  | 0[bB][01_]+
  | [0-9][0-9_]*(?:\.[0-9_]*)?(?:[eE][+-]?[0-9_]+)?
  | \.[0-9][0-9_]*(?:[eE][+-]?[0-9_]+)?
""", re.X)

_MULTI = ["...", "..=", "==", "~=", "<=", ">=", "..", "::",
          "+=", "-=", "*=", "/=", "%=", "^="]
_SINGLE = set("+-*/%^#=<>(){}[];:,.") | {"|", "&", "~", "?", "\\"}


def parse_number(text):
    t = text.replace("_", "")
    low = t.lower()
    if low.startswith("0x"):
        body = t[2:]
        if "p" in body.lower():
            mant, exp = re.split(r"[pP]", body, maxsplit=1)
            exp = int(exp)
        else:
            mant, exp = body, 0
        if "." in mant:
            ip, fp = mant.split(".", 1)
            v = int(ip or "0", 16) + (int(fp or "0", 16) / (16 ** len(fp)) if fp else 0)
        else:
            v = int(mant or "0", 16)
        return float(v) * (2.0 ** exp)
    if low.startswith("0b"):
        return float(int(t[2:], 2))
    return float(t)


def tokenize(src):
    tokens = []
    i = 0
    n = len(src)
    while i < n:
        c = src[i]
        if c in " \t\r\n\f\v":
            i += 1
            continue
        if src.startswith("--", i):
            # long comment?
            j = i + 2
            if j < n and src[j] == "[":
                r = _long_bracket_level(src, j)
                if r is not None:
                    lvl, start = r
                    close = "]" + "=" * lvl + "]"
                    end = src.find(close, start)
                    if end < 0:
                        raise LexError("unterminated long comment")
                    i = end + len(close)
                    continue
            end = src.find("\n", i)
            i = n if end < 0 else end
            continue
        if c == "[":
            r = _read_long_string(src, i)
            if r is not None:
                val, i = r
                tokens.append(Token("string", val, i))
                continue
        if c in "\"'":
            val, i = _read_quoted(src, i)
            tokens.append(Token("string", val, i))
            continue
        if c.isdigit() or (c == "." and i + 1 < n and src[i+1].isdigit()):
            m = _NUM_RE.match(src, i)
            text = m.group(0)
            # avoid swallowing '..' concat: number regex already stops before second dot
            tokens.append(Token("number", parse_number(text), i))
            i = m.end()
            continue
        if c.isalpha() or c == "_":
            j = i + 1
            while j < n and (src[j].isalnum() or src[j] == "_"):
                j += 1
            word = src[i:j]
            tokens.append(Token("keyword" if word in KEYWORDS else "name", word, i))
            i = j
            continue
        matched = False
        for op in _MULTI:
            if src.startswith(op, i):
                tokens.append(Token("symbol", op, i))
                i += len(op)
                matched = True
                break
        if matched:
            continue
        if c in _SINGLE:
            tokens.append(Token("symbol", c, i))
            i += 1
            continue
        raise LexError(f"unexpected character {c!r} at offset {i}")
    tokens.append(Token("eof", None, n))
    return tokens
