"""Lua value semantics (5.1, doubles) for constant evaluation."""
import math


def is_ident(s):
    if not s:
        return False
    if not (s[0].isalpha() or s[0] == "_"):
        return False
    return all(c.isalnum() or c == "_" for c in s)


KEYWORDS = {
    "and", "break", "continue", "do", "else", "elseif", "end", "false",
    "for", "function", "goto", "if", "in", "local", "nil", "not", "or",
    "repeat", "return", "then", "true", "until", "while",
}


def fmt_number(v):
    """Format a float the way Lua source would be most naturally written."""
    if isinstance(v, bool):
        v = float(v)
    v = float(v)
    if math.isnan(v):
        return "(0/0)"
    if math.isinf(v):
        return "(1/0)" if v > 0 else "(-1/0)"
    if v == 0:
        return "-0" if math.copysign(1.0, v) < 0 else "0"
    if v == math.floor(v) and abs(v) < 1e15:
        return str(int(v))
    # Lua uses %.14g for number->string; for source literals use repr-ish shortest.
    s = repr(v)
    if s.endswith(".0"):
        s = s[:-2]
    return s


def lua_num_to_str(v):
    """Lua 5.1 string conversion of a number: %.14g"""
    v = float(v)
    if v == 0:
        return "-0" if math.copysign(1.0, v) < 0 else "0"
    if math.isinf(v):
        return "inf" if v > 0 else "-inf"
    if math.isnan(v):
        return "nan"
    s = "%.14g" % v
    return s


def truthy(v):
    """v is a python representation: None=nil, bool, float, bytes."""
    return not (v is None or v is False)


def lua_mod(a, b):
    # Lua: a - floor(a/b)*b  (floored modulo)
    return a - math.floor(a / b) * b


class EvalError(Exception):
    pass


def eval_binop(op, a, b):
    if op == "+":
        return _arith(a, b, lambda x, y: x + y)
    if op == "-":
        return _arith(a, b, lambda x, y: x - y)
    if op == "*":
        return _arith(a, b, lambda x, y: x * y)
    if op == "/":
        return _arith(a, b, lambda x, y: _div(x, y))
    if op == "%":
        return _arith(a, b, lambda x, y: lua_mod(x, y))
    if op == "^":
        return _arith(a, b, lambda x, y: _pow(x, y))
    if op == "..":
        return _concat(a) + _concat(b)
    if op == "==":
        return _eq(a, b)
    if op == "~=":
        return not _eq(a, b)
    if op == "<":
        return _compare(a, b, lambda x, y: x < y)
    if op == "<=":
        return _compare(a, b, lambda x, y: x <= y)
    if op == ">":
        return _compare(a, b, lambda x, y: x > y)
    if op == ">=":
        return _compare(a, b, lambda x, y: x >= y)
    if op == "and":
        return b if truthy(a) else a
    if op == "or":
        return a if truthy(a) else b
    if op == "&":
        return float(int(a) & int(b))
    if op == "|":
        return float(int(a) | int(b))
    if op == "~":
        return float(int(a) ^ int(b))
    raise EvalError(f"unknown op {op}")


def _to_num(v):
    if isinstance(v, float):
        return v
    if isinstance(v, bytes):
        try:
            return float(v.decode("latin-1").strip())
        except ValueError:
            raise EvalError("bad number")
    if isinstance(v, bool):
        raise EvalError("boolean arithmetic")
    raise EvalError("non-number arithmetic")


def _arith(a, b, fn):
    return float(fn(_to_num(a), _to_num(b)))


def _div(x, y):
    if y == 0:
        if x == 0:
            return math.nan
        return math.copysign(math.inf, x) * math.copysign(1.0, y)
    return x / y


def _pow(x, y):
    try:
        r = x ** y
    except Exception:
        raise EvalError("pow domain")
    if isinstance(r, complex):
        raise EvalError("pow domain")
    return float(r)


def _concat(v):
    if isinstance(v, bytes):
        return v
    if isinstance(v, float):
        return lua_num_to_str(v).encode()
    raise EvalError("concat non-string")


def _eq(a, b):
    if type(a) is not type(b):
        # numbers vs strings never equal; bool vs number never equal
        return False
    return a == b


def _compare(a, b, fn):
    if isinstance(a, float) and isinstance(b, float):
        return fn(a, b)
    if isinstance(a, bytes) and isinstance(b, bytes):
        return fn(a, b)
    raise EvalError("compare incomparable")


def eval_unop(op, a):
    if op == "-":
        return float(-_to_num(a))
    if op == "not":
        return not truthy(a)
    if op == "#":
        if isinstance(a, bytes):
            return float(len(a))
        raise EvalError("len non-string")
    if op == "~":
        return float(~int(_to_num(a)))
    raise EvalError(f"unknown unop {op}")
