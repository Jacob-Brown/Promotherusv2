"""EncryptStrings deobfuscation for prometheus-lua's Prometheus.

The decryptor is a `do ... end` block inserted at the top of the script.
Constants embedded in it (multipliers/addends mod 2^45, multiplier mod 257,
and the initial prevVal) fully determine the per-string stream cipher, so
every STRINGS[DECRYPT(cipher, seed)] pair can be decrypted statically.
"""
import math
from .nodes import N, clone, walk_all
from .scope import analyze
from .util import all_blocks, refs_to, binding_of
from .fold import fold_expr


MOD45 = 35184372088832  # 2^45


class Decryptor:
    def __init__(self, mul45, add45, mul8, secret8, decrypt_binding, strings_binding, do_stmt):
        self.mul45 = mul45
        self.add45 = add45
        self.mul8 = mul8
        self.secret8 = secret8
        self.decrypt_binding = decrypt_binding
        self.strings_binding = strings_binding
        self.do_stmt = do_stmt
        self._cache = {}

    def decrypt(self, cipher, seed):
        key = (cipher, seed)
        if key in self._cache:
            return self._cache[key]
        mul45, add45, mul8 = self.mul45, self.add45, self.mul8
        state45 = seed % MOD45
        state8 = seed % 255 + 2
        prev_values = []
        prev_val = self.secret8
        out = bytearray()

        def get_random_32():
            nonlocal state45, state8
            state45 = (state45 * mul45 + add45) % MOD45
            while True:
                state8 = (state8 * mul8) % 257
                if state8 != 1:
                    break
            r = state8 % 32
            shift = 13 - (state8 - r) / 32
            n = math.floor(state45 / (2.0 ** shift)) % 4294967296 / (2.0 ** r)
            return math.floor((n % 1) * 4294967296) + math.floor(n)

        def next_byte():
            nonlocal prev_values
            if not prev_values:
                rnd = get_random_32()
                low16 = rnd % 65536
                high16 = (rnd - low16) / 65536
                b1 = low16 % 256
                b2 = (low16 - low16 % 256) / 256
                b3 = high16 % 256
                b4 = (high16 - high16 % 256) / 256
                prev_values = [int(b1), int(b2), int(b3), int(b4)]
            return prev_values.pop()

        for cb in cipher:
            prev_val = (cb + next_byte() + prev_val) % 256
            out.append(prev_val)
        result = bytes(out)
        self._cache[key] = result
        return result


def _num(node):
    node = fold_expr(clone(node))
    if node.kind == "number":
        return node.value
    return None


def _find_decryptor(root):
    """Locate decryptor do-block(s) and extract parameters. Returns Decryptor or None."""
    for blk in all_blocks(root):
        for st in blk.stmts:
            if st.kind != "do":
                continue
            dec = _try_decryptor_block(st)
            if dec is not None:
                return dec
    return None


def _try_decryptor_block(do_stmt):
    # Find patterns anywhere inside:
    #  state45 update:  x = (x * MUL45 + ADD45) % 35184372088832
    #  state8 update:   y = (y * MUL8) % 257
    #  DECRYPT function: params (str, seed); initial prevVal = SECRET before loop
    #  STRINGS assignment: stringsVar = setmetatable({}, {...})
    mul45 = add45 = mul8 = None
    decrypt_fn = None
    strings_binding = None
    for n in walk_all(do_stmt):
        if n.kind == "assign" and len(n.targets) == 1 and len(n.exprs) == 1:
            lhs, rhs = n.targets[0], n.exprs[0]
            if rhs.kind == "binop" and rhs.op == "%" and rhs.right.kind == "number" and rhs.right.value == MOD45:
                inner = rhs.left
                if inner.kind == "binop" and inner.op == "+" and inner.left.kind == "binop" and inner.left.op == "*":
                    m = _num(inner.left.right)
                    a = _num(inner.right)
                    if m is not None and a is not None:
                        mul45, add45 = m, a
            if rhs.kind == "binop" and rhs.op == "%" and rhs.right.kind == "number" and rhs.right.value == 257:
                inner = rhs.left
                if inner.kind == "binop" and inner.op == "*" and inner.left.kind == lhs.kind and getattr(inner.left, "name", None) == getattr(lhs, "name", None):
                    m = _num(inner.right)
                    if m is not None:
                        mul8 = m
            # STRINGS: x = setmetatable({}, {...})
            if rhs.kind == "call" and lhs.kind == "var":
                callee = rhs.func
                is_setmeta = (callee.kind == "var" and callee.name == "setmetatable" and getattr(callee, "_binding", None) is None) or \
                             (callee.kind == "index" and callee.base.kind == "var" and callee.base.name == "setmetatable")
                if is_setmeta and rhs.args and rhs.args[0].kind == "table":
                    strings_binding = getattr(lhs, "_binding", None)
        if n.kind == "funcdecl" and n.name and not n.indices:
            # candidate DECRYPT function: body has `return seedParam` and prevVal init
            dec = _analyze_decrypt_fn(n)
            if dec is not None:
                decrypt_fn = (n, dec)
        if n.kind == "assign" and len(n.exprs) == 1 and n.exprs[0].kind == "function":
            dec = _analyze_decrypt_fn(n.exprs[0])
            if dec is not None:
                # target binding
                tgt = n.targets[0]
                if tgt.kind == "var":
                    decrypt_fn = (n.exprs[0], (dec, getattr(tgt, "_binding", None)))
    if mul45 is None or add45 is None or mul8 is None or decrypt_fn is None or strings_binding is None:
        return None
    _fn, (secret8, decrypt_binding) = decrypt_fn[0], decrypt_fn[1]
    if decrypt_binding is None:
        # funcdecl with symbol binding
        decrypt_binding = getattr(_fn, "_binding", None)
        if decrypt_binding is None:
            binds = getattr(_fn, "_bindings", None)
            if binds:
                decrypt_binding = binds[0]
    if secret8 is None or decrypt_binding is None:
        return None
    return Decryptor(mul45, add45, mul8, secret8, decrypt_binding, strings_binding, do_stmt)


def _analyze_decrypt_fn(fn):
    """fn: funcdecl or function node. Returns (secret8, binding?) or None."""
    body = fn.body
    if len(fn.params) != 2:
        return None
    # prevVal pattern inside loop: prev = (byte(...) + rnd() + prev) % 256
    # find ForNum loop, inside it an assign with %256 where LHS var appears in RHS sum
    prev_var = None
    for n in walk_all(body):
        if n.kind == "assign" and len(n.targets) == 1 and len(n.exprs) == 1:
            lhs, rhs = n.targets[0], n.exprs[0]
            if lhs.kind == "var" and rhs.kind == "binop" and rhs.op == "%" and rhs.right.kind == "number" and rhs.right.value == 256:
                # LHS var appears in RHS tree
                for x in walk_all(rhs):
                    if x.kind == "var" and x.name == lhs.name:
                        prev_var = lhs.name
                        break
    if prev_var is None:
        return None
    # initial assignment prev_var = SECRET (a plain number) before the loop
    secret = None
    for n in walk_all(body):
        if n.kind == "assign" and len(n.targets) == 1 and len(n.exprs) == 1:
            lhs, rhs = n.targets[0], n.exprs[0]
            if lhs.kind == "var" and lhs.name == prev_var and rhs.kind == "number":
                secret = rhs.value
                break
        if n.kind == "localdecl":
            for nm, e in zip(n.names, n.exprs):
                if nm == prev_var and e.kind == "number":
                    secret = e.value
    if secret is None:
        return None
    return (int(secret), None)


def apply(root):
    analyze(root)
    dec = _find_decryptor(root)
    if dec is None:
        return False
    changed = [False]

    def is_strings_index(node):
        return (node.kind == "index" and node.base.kind == "var"
                and getattr(node.base, "_binding", None) is dec.strings_binding)

    def replacer(node):
        if node.kind == "index" and is_strings_index(node):
            call = node.index
            if call.kind == "call" and call.func.kind == "var" and \
               getattr(call.func, "_binding", None) is dec.decrypt_binding and len(call.args) == 2:
                cipher_node = fold_expr(clone(call.args[0]))
                seed_node = fold_expr(clone(call.args[1]))
                if cipher_node.kind == "string" and seed_node.kind == "number":
                    seed = int(seed_node.value)
                    plain = dec.decrypt(cipher_node.value, seed)
                    changed[0] = True
                    return N("string", value=plain)
        return None

    from .nodes import transform
    transform(root, replacer)
    if not changed[0]:
        return False
    # remove decryptor if no references remain to either binding (outside the block itself)
    refs_dec = [r for r in refs_to(root, dec.decrypt_binding)]
    refs_str = [r for r in refs_to(root, dec.strings_binding)]
    def outside_do(refs):
        do_ids = {id(x) for x in walk_all(dec.do_stmt)}
        return [r for r in refs if id(r) not in do_ids]
    if not outside_do(refs_dec) and not outside_do(refs_str):
        # remove do block
        for blk in all_blocks(root):
            if dec.do_stmt in blk.stmts:
                blk.stmts.remove(dec.do_stmt)
                break
        # remove the `local decrypt, strings` declaration if now unused
        analyze(root)
        for blk in all_blocks(root):
            for st in list(blk.stmts):
                if st.kind == "localdecl" and not st.exprs and st.names:
                    binds = getattr(st, "_bindings", []) or []
                    keep = []
                    for nm, b in zip(st.names, binds):
                        if b is dec.decrypt_binding or b is dec.strings_binding:
                            continue
                        keep.append((nm, b))
                    if len(keep) != len(st.names):
                        if keep:
                            st.names = [k[0] for k in keep]
                            st._bindings = [k[1] for k in keep]
                        else:
                            blk.stmts.remove(st)
    return True
