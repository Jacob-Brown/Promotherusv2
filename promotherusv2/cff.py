"""CFF (control-flow flattening) deobfuscation for Prometheus output.

Structure of a Prometheus CFF container:
    return (function(getfenvVar, envVar, unpackVar, newproxyVar,
                     setmetatableVar, getmetatableVar, selectVar, argVar,
                     tonumberVar, errorVar, getfenv2Var, setfenvVar,
                     <helpers shuffled...>)
        <helpers = ...>
        return createVarargClosure(startId, {alloc(), ...}, env)(unpack(argVar))
    end)(getfenv and getfenv() or _ENV, unpack or table.unpack, newproxy,
        setmetatable, getmetatable, select, {n=select("#",...),...},
        tonumber, error, getfenv, setfenv)

Container:
    function(pos, args, upvals, gcObj, env)
        local <regs...>
        [local spill = {}]
        while pos do  <threshold dispatch tree>  end
        pos = #gcObj
        return unpackPacked(retVar)
    end

Deobfuscation:
 1. Identify helpers by shape (container, callFunction, pack,
    unpackPacked, alloc/free/proxy/gc, create closures, upvalues table).
 2. Extract dispatch leaf blocks; resolve each block's numeric id from
    its range + successor references.
 3. Per function (container group): build a CFG over blocks:
      - pos assignments give edges; conditional pos exprs give branches.
      - statements are desugared (registers -> vars, env[...] -> globals,
        upvalue cells -> plain vars, pack/unpack eliminated, FORINC/FORCHECK
        patterns folded back to for loops).
 4. Structure the CFG into nested if/while/repeat/for/do using a
    dominator-based structuring pass with loop headers.
"""
import sys
from .nodes import N, Node, walk_all, clone
from .scope import Binding, analyze as _analyze
from .fold import fold_expr, literal_value, _NOT_LITERAL
from .util import all_blocks

sys.setrecursionlimit(1000000)
MAX_REGS = 100


# ------------------------------------------------------------------ utils

def _is_number(node, value=None):
    return node.kind == "number" and (value is None or node.value == value)


def _num(node):
    return node.value if node.kind == "number" else None


def _var_name(node):
    return node.name if node.kind == "var" else None


def _children(node):
    from .nodes import iter_children
    return list(iter_children(node))


def _binding_of(node):
    return getattr(node, "_binding", None)


def _analyze_safe(root):
    try:
        _analyze(root)
    except Exception:
        pass


def _env_index_str(node):
    """If node is envVar[string] return string bytes else None."""
    if node.kind != "index" or node.index.kind != "string":
        return None
    return node.index.value


# ------------------------------------------------------------------ helper classification

class Helpers:
    pass


def _fn_single_return(fn):
    if len(fn.body.stmts) == 1 and fn.body.stmts[0].kind == "return":
        return fn.body.stmts[0]
    return None


def _classify(fn):
    """Return (kind, data) for a helper function literal."""
    body = fn.body.stmts
    params = fn.params

    # container: 5 params, body has while(posVar)
    if len(params) == 5:
        ci = _match_container(fn)
        if ci is not None:
            return ("container", ci)

    # callFunction: function(f, env, ...) ... return f(...) end
    if len(params) >= 2 and fn.vararg:
        for st in body:
            if st.kind == "return" and len(st.exprs) == 1:
                e = st.exprs[0]
                if e.kind == "call" and e.func.kind == "var" and e.func.name == params[0]:
                    return ("callFunction", None)

    # pack: function(...) return {[countKey]=select("#",...), ...} end
    # countKey may be a pool index expression w[k] (Cff string sharing) or a
    # string literal "n".
    if fn.vararg and not params:
        r = _fn_single_return(fn)
        if r and len(r.exprs) == 1 and r.exprs[0].kind == "table":
            for en in r.exprs[0].entries:
                if en.key is not None and en.value.kind == "call":
                    fk = en.value.func
                    if fk.kind == "var" and len(en.value.args) == 2 \
                       and en.value.args[1].kind == "vararg":
                        return ("pack", en.key)

    # unpackPacked: function(v) return unpack(v, 1, v.n) end
    if len(params) == 1 and not fn.vararg:
        r = _fn_single_return(fn)
        if r and len(r.exprs) == 1:
            e = r.exprs[0]
            if e.kind == "call" and len(e.args) == 3 and _is_number(e.args[1], 1.0) \
               and e.args[2].kind == "index" and e.args[2].base.kind == "var" \
               and e.args[2].base.name == params[0]:
                return ("unpackPacked", e.args[2].index)

    # alloc: function() id=id+1; refs[id]=1; return id end
    if not params and not fn.vararg and len(body) == 3:
        if body[-1].kind == "return":
            return ("alloc", None)

    # free: function(id) refs[id]=refs[id]-1 if refs[id]==0 then ... end end
    if len(params) == 1 and not fn.vararg:
        for st in body:
            if st.kind == "assign" and len(st.targets) == 1 and st.targets[0].kind == "index":
                t = st.targets[0]
                if t.base.kind == "var" and t.index.kind == "var" and t.index.name == params[0]:
                    return ("free", None)

    # proxy: function(entries) ... newproxy/setmetatable ... end
    # gc: function(self) local i,v=1,self[1] while v do ... end end
    if len(params) == 1:
        txt_has = _contains_str_const(fn, {b"__gc"})
        if txt_has:
            return ("proxy", None)
        # gcfunc has while loop on second local
        for st in body:
            if st.kind == "while":
                return ("gcfunc", None)

    # create closures: function(pos, upvals, env) ... return f end
    if len(params) == 3:
        kind = _classify_factory(fn)
        if kind:
            return kind

    return (None, None)


def _pack_count_key(tbl):
    for en in tbl.entries:
        if en.key is not None and en.key.kind == "string" and en.key.value == b"n":
            return "n"
    return "n"


def _contains_str_const(node, vals):
    for n in walk_all(node):
        if n.kind == "string" and n.value in vals:
            return True
    return False


def _classify_factory(fn):
    body = fn.body.stmts
    if len(body) < 2:
        return None
    ret = body[-1]
    if ret.kind != "return" or len(ret.exprs) != 1 or ret.exprs[0].kind != "var":
        return None
    fname = ret.exprs[0].name
    for st in body:
        if st.kind == "localdecl" and len(st.names) == 1 and st.names[0] == fname:
            if not st.exprs or st.exprs[0].kind != "function":
                return None
            inner = st.exprs[0]
            for sub in walk_all(inner):
                if sub.kind == "call" and len(sub.args) == 5:
                    return ("createVararg" if inner.vararg else "createFixed", len(inner.params))
            return None
    return None


class ContainerInfo:
    pass


def _match_container(fn):
    if len(fn.params) != 5:
        return None
    info = ContainerInfo()
    info.fn = fn
    info.pos_name, info.args_name, info.upvals_name, info.gc_name, info.env_name = fn.params
    info.regs = []
    info.spill_name = None
    info.while_stmt = None
    info.ret_name = None
    for st in fn.body.stmts:
        if st.kind == "localdecl" and st.exprs and len(st.exprs) == 1 \
           and st.exprs[0].kind == "table" and not st.exprs[0].entries:
            info.spill_name = st.names[0]
        elif st.kind == "localdecl" and not st.exprs:
            info.regs.extend(st.names)
        elif st.kind == "while":
            info.while_stmt = st
        elif st.kind == "assign" and len(st.targets) == 1 and st.targets[0].kind == "var" \
             and st.targets[0].name == info.pos_name:
            pass
        elif st.kind == "return" and len(st.exprs) == 1:
            e = st.exprs[0]
            if e.kind == "call" and len(e.args) == 1 and e.args[0].kind == "var":
                info.ret_name = e.args[0].name
    if info.while_stmt is None:
        return None
    w = info.while_stmt
    if w.cond.kind != "var" or w.cond.name != info.pos_name:
        return None
    if len(w.body.stmts) != 1 or w.body.stmts[0].kind != "if":
        return None
    info.dispatch_if = w.body.stmts[0]
    return info


# ------------------------------------------------------------------ top level

def _match_top(root):
    """Returns dict with helpers info or None."""
    if root.kind != "block":
        return None
    ret_call = None
    pool_decl = None
    for st in root.stmts:
        if st.kind == "localdecl" and len(st.exprs) == 1 and st.exprs[0].kind == "table":
            pool_decl = st
        elif st.kind == "return" and len(st.exprs) == 1 and st.exprs[0].kind == "call":
            ret_call = st.exprs[0]
    if ret_call is None:
        return None
    outer = ret_call.func
    if outer.kind != "function":
        return None
    # outer params: 11 runtime slots + helpers
    helpers = Helpers()
    helpers.container = None
    helpers.call_function = None
    helpers.pack = None
    helpers.unpack_packed = None
    helpers.alloc = None
    helpers.free = None
    helpers.proxy = None
    helpers.gcfunc = None
    helpers.factories = {}       # binding name -> (kind, arity, fn)
    helpers.upvalues_table = None
    helpers.upvalues_refs = None
    helpers.current_upval_id = None
    helpers.env_var = None
    helpers.getfenv_var = None
    helpers.setfenv_var = None
    helpers.tonumber_var = None
    helpers.error_var = None
    helpers.select_var = None
    helpers.unpack_var = None
    helpers.newproxy_var = None
    helpers.setmetatable_var = None
    helpers.getmetatable_var = None
    helpers.arg_var = None
    helpers.upval_ids = []

    # classify outer params by the call-site argument expressions
    for i, (pname, arg) in enumerate(zip(outer.params, ret_call.args)):
        b = None
        for pb in getattr(outer, "_param_bindings", []) or []:
            if pb.name == pname:
                b = pb
                break
        pname_used = pname
        # map by argument shape first
        kind = _arg_kind(arg)
        if kind == "env":
            helpers.env_var = pname
        elif kind == "getfenv":
            helpers.getfenv_var = pname
        elif kind == "setfenv":
            helpers.setfenv_var = pname
        elif kind == "tonumber":
            helpers.tonumber_var = pname
        elif kind == "error":
            helpers.error_var = pname
        elif kind == "select":
            helpers.select_var = pname
        elif kind == "unpack":
            helpers.unpack_var = pname
        elif kind == "newproxy":
            helpers.newproxy_var = pname
        elif kind == "setmetatable":
            helpers.setmetatable_var = pname
        elif kind == "getmetatable":
            helpers.getmetatable_var = pname
        elif kind == "argtable":
            helpers.arg_var = pname

    # helper assignments in outer body
    for st in outer.body.stmts:
        if st.kind == "assign":
            for t, e in zip(st.targets, st.exprs):
                if t.kind != "var":
                    continue
                nm = t.name
                if e.kind == "function":
                    k, data = _classify(e)
                    if k == "container":
                        helpers.container = (nm, e, data)
                    elif k == "callFunction":
                        helpers.call_function = (nm, e)
                    elif k == "pack":
                        helpers.pack = (nm, e, data)
                    elif k == "unpackPacked":
                        helpers.unpack_packed = (nm, e, data)
                    elif k == "alloc":
                        helpers.alloc = (nm, e)
                    elif k == "free":
                        helpers.free = (nm, e)
                    elif k == "proxy":
                        helpers.proxy = (nm, e)
                    elif k == "gcfunc":
                        helpers.gcfunc = (nm, e)
                    elif k == "createVararg":
                        helpers.factories[nm] = ("vararg", None, e)
                    elif k == "createFixed":
                        helpers.factories[nm] = ("fixed", data, e)
                elif e.kind == "table" and not e.entries:
                    # upvalues table or refs table; distinguish by usage later
                    if helpers.upvalues_table is None and st is outer.body.stmts[0]:
                        pass
                    # record candidate
                    helpers.upval_ids.append(("table", nm))

    if helpers.container is None:
        return None

    # identify upvaluesTable / refs / currentId by scanning helper bodies
    _identify_upval_helpers(helpers, outer)

    # entry: return create(startId, {alloc(),...}, env)(unpack(argVar))
    start_id = None
    entry_factory = None
    for st in outer.body.stmts:
        if st.kind == "return" and len(st.exprs) == 1:
            e = st.exprs[0]
            if e.kind == "call" and e.func.kind == "call":
                inner = e.func
                if inner.func.kind == "var" and inner.args and inner.args[0].kind == "number":
                    start_id = int(inner.args[0].value)
                    entry_factory = inner.func.name
    if start_id is None:
        return None

    return {
        "root": root,
        "pool_decl": pool_decl,
        "ret_call": ret_call,
        "outer": outer,
        "helpers": helpers,
        "start_id": start_id,
        "entry_factory": entry_factory,
    }


def _arg_kind(arg):
    """Classify a call-site argument expression for the outer function."""
    if arg.kind == "var":
        return {"getfenv": "getfenv", "setfenv": "setfenv", "tonumber": "tonumber",
                "error": "error", "select": "select", "newproxy": "newproxy",
                "setmetatable": "setmetatable", "getmetatable": "getmetatable"}.get(arg.name)
    if arg.kind == "binop":
        # getfenv and getfenv() or _ENV  -> env ; unpack or table.unpack -> unpack
        s = _expr_text(arg)
        if b"getfenv" in s and b"_ENV" in s:
            return "env"
        if b"unpack" in s:
            return "unpack"
    if arg.kind == "index":
        # table.unpack
        if arg.base.kind == "var" and arg.base.name == "table" and arg.index.kind == "string" \
           and arg.index.value == b"unpack":
            return "unpack"
    if arg.kind == "table":
        for en in arg.entries:
            if en.key is not None and en.key.kind == "string" and en.key.value == b"n":
                return "argtable"
    return None


def _expr_text(node):
    from .unparser import unparse
    try:
        return unparse(node).encode("latin-1", "replace")
    except Exception:
        return b""


def _identify_upval_helpers(h, outer):
    # refs table: indexed in alloc/gc/free bodies with number keys via id var
    # upvaluesTable: indexed with register var in container blocks
    # currentUpvalId: the var incremented in alloc
    refs_candidates = set()
    for nameinfo in (h.alloc, h.free, h.gcfunc):
        if nameinfo is None:
            continue
        _n, fn = nameinfo[0], nameinfo[1]
        for n in walk_all(fn):
            if n.kind == "index" and n.base.kind == "var":
                refs_candidates.add(n.base.name)
    # the container's upvalue reads use upvaluesTable[reg]; find tables indexed
    # in container by register vars that are NOT spill
    ci = h.container[2]
    spill = ci.spill_name
    container_tables = set()
    for n in walk_all(ci.fn):
        if n.kind == "index" and n.base.kind == "var" and n.base.name != ci.upvals_name:
            container_tables.add(n.base.name)
    # entries table: nilled in free/gcfunc when refcount hits 0.
    # refs table: decremented there. outer_tables: declared outer tables.
    outer_tables = [nm for (kind, nm) in h.upval_ids if kind == "table"]
    entries_nm = None
    for nameinfo in (h.free, h.gcfunc):
        if nameinfo is None:
            continue
        fn = nameinfo[1]
        for n in walk_all(fn):
            if n.kind == "assign":
                for t, e in zip(n.targets, n.exprs):
                    if t.kind == "index" and t.base.kind == "var" and e.kind == "nil":
                        entries_nm = t.base.name
    if entries_nm is not None:
        h.upvalues_table = entries_nm
        for nm in outer_tables:
            if nm != entries_nm and nm != spill:
                h.upvalues_refs = nm
                break
    else:
        for nm in outer_tables:
            if nm in refs_candidates and h.upvalues_refs is None:
                h.upvalues_refs = nm
            elif nm != spill:
                if h.upvalues_table is None:
                    h.upvalues_table = nm
                elif h.upvalues_refs is None:
                    h.upvalues_refs = nm
    # current id: var assigned `x = x + 1` in alloc
    if h.alloc:
        fn = h.alloc[1]
        for st in fn.body.stmts:
            if st.kind == "assign" and len(st.targets) == 1 and st.targets[0].kind == "var":
                tn = st.targets[0].name
                e = st.exprs[0] if st.exprs else None
                if e is not None and e.kind == "binop" and e.op == "+" \
                   and e.left.kind == "var" and e.left.name == tn:
                    h.current_upval_id = tn
    # gcfunc name used by proxy: not needed deeply


# ------------------------------------------------------------------ dispatch

def _extract_threshold(cond, pos_name):
    if cond.kind != "binop":
        return None
    l, r, op = cond.left, cond.right, cond.op
    if op == "<" and l.kind == "var" and l.name == pos_name and r.kind == "number":
        return (r.value, "lt")
    if op == ">" and r.kind == "var" and r.name == pos_name and l.kind == "number":
        return (l.value, "lt")
    if op == ">" and l.kind == "var" and l.name == pos_name and r.kind == "number":
        return (r.value, "gt")
    if op == "<" and r.kind == "var" and r.name == pos_name and l.kind == "number":
        return (l.value, "gt")
    return None


def _collect_ranges(if_node, pos_name):
    ranges = []

    def handle_branch(blk, lo, hi):
        if blk is None:
            return
        if len(blk.stmts) == 1 and blk.stmts[0].kind == "if" \
           and _extract_threshold(blk.stmts[0].cond, pos_name) is not None:
            rec(blk.stmts[0], lo, hi)
            return
        ranges.append((lo, hi, blk))

    def rec(ifn, lo, hi):
        th = _extract_threshold(ifn.cond, pos_name)
        if th is None:
            ranges.append((lo, hi, ifn))
            return
        bound, cmp_ = th
        if cmp_ == "lt":
            true_rng = (lo, bound)
            false_rng = (bound, hi)
        else:
            true_rng = (bound, hi)
            false_rng = (lo, bound)
        handle_branch(ifn.body, true_rng[0], true_rng[1])
        cur_lo, cur_hi = false_rng
        for el in ifn.elseifs:
            th2 = _extract_threshold(el.cond, pos_name)
            if th2 is None:
                ranges.append((cur_lo, cur_hi, el.body))
                cur_lo = None
                break
            b2, c2 = th2
            if c2 == "lt":
                handle_branch(el.body, cur_lo, b2)
                cur_lo = b2
            else:
                handle_branch(el.body, b2, cur_hi)
                cur_hi = b2
        if cur_lo is not None and ifn.elsebody is not None:
            handle_branch(ifn.elsebody, cur_lo, cur_hi)

    rec(if_node, float("-inf"), float("inf"))
    return ranges


# ------------------------------------------------------------------ block model

class CfgBlock:
    _next = 0

    def __init__(self, bid, lo, hi, node):
        CfgBlock._next += 1
        self.uid = CfgBlock._next
        self.bid = bid            # numeric dispatch id or None
        self.lo = lo
        self.hi = hi
        self.node = node          # original block node (dispatch leaf)
        self.stmts = []           # cleaned statements (excluding pos jumps at end)
        self.edges = []           # list of Edge
        self.pred = []
        self.is_merge = False

    def __repr__(self):
        return f"<Blk {self.bid} {self.uid}>"


class Edge:
    __slots__ = ("target_bid", "cond", "target", "kind")

    def __init__(self, target_bid, cond, kind):
        self.target_bid = target_bid  # float id or None(EXIT sentinel object)
        self.cond = cond              # None = unconditional
        self.target = None            # CfgBlock or "exit"
        self.kind = kind              # 'jump'|'cond_true'|'cond_false'|'native'


EXIT = object()


class Ctx:
    def __init__(self, top):
        self.top = top
        self.h = top["helpers"]
        ci = self.h.container[2]
        self.ci = ci
        self.pos_name = ci.pos_name
        self.args_name = ci.args_name
        self.upvals_name = ci.upvals_name
        self.gc_name = ci.gc_name
        self.env_name = ci.env_name
        self.env_binding_id = None
        for pb in getattr(ci.fn, "_param_bindings", []) or []:
            if pb.name == ci.env_name:
                self.env_binding_id = pb.id
                break
        self.reg_names = set(ci.regs)
        self.spill_name = ci.spill_name
        self.ret_name = ci.ret_name
        self.reg_var_of = {}      # register-name/spill-index -> binding var name
        self.call_function_name = self.h.call_function[0] if self.h.call_function else None
        self.pack_name = self.h.pack[0] if self.h.pack else None
        self.pack_count_key = (self.h.pack[2] if self.h.pack else "n")
        self.unpack_packed_name = self.h.unpack_packed[0] if self.h.unpack_packed else None
        self.free_name = self.h.free[0] if self.h.free else None
        self.alloc_name = self.h.alloc[0] if self.h.alloc else None
        self.upvalues_table_name = self.h.upvalues_table
        self.upvalues_refs_name = self.h.upvalues_refs
        self.tonumber_name = self.h.tonumber_var
        self.error_name = self.h.error_var
        self.select_name = self.h.select_var
        self.unpack_name = self.h.unpack_var
        self.getfenv_name = self.h.getfenv_var
        self.setfenv_name = self.h.setfenv_var
        self.newproxy_name = self.h.newproxy_var
        self.setmetatable_name = self.h.setmetatable_var
        self.getmetatable_name = self.h.getmetatable_var
        # pool handling
        self.pool_name = None
        self.pool_values = None
        if top["pool_decl"] is not None:
            self.pool_name = top["pool_decl"].names[0]
            tbl = top["pool_decl"].exprs[0]
            vals = []
            for en in tbl.entries:
                lv = literal_value(en.value)
                vals.append(lv)
            self.pool_values = vals


def _reg_key(node, ctx):
    """If node is a register read (var in reg_names) or spill read
    spillTable[number], return a hashable key; else None."""
    if node.kind == "var" and node.name in ctx.reg_names:
        return ("reg", node.name)
    if node.kind == "index" and ctx.spill_name and node.base.kind == "var" \
       and node.base.name == ctx.spill_name and node.index.kind == "number":
        return ("spill", int(node.index.value))
    return None


def _is_env_index(node, ctx):
    return node.kind == "index" and node.base.kind == "var" \
        and node.base.name in (ctx.env_name, "_ENV")


def _is_upvals_param_index(e, ctx):
    return e.kind == "index" and e.base.kind == "var" and e.base.name == ctx.upvals_name \
        and e.index.kind == "number"


def _reg_target_key(t, ctx):
    if t.kind == "var" and t.name in ctx.reg_names:
        return ("reg", t.name)
    if t.kind == "index" and ctx.spill_name and t.base.kind == "var" \
       and t.base.name == ctx.spill_name and t.index.kind == "number":
        return ("spill", int(t.index.value))
    return None


def _is_const_str(node):
    return node.kind == "string"


# ------------------------------------------------------------------ statement desugaring

# ======================================================================
#  Structuring engine
# ======================================================================

class GroupInfo:
    def __init__(self, start_id, factory_name):
        self.start_id = float(start_id)
        self.factory_name = factory_name
        self.kind = None
        self.arity = None
        self.named_count = 0
        self.entry_cells = []
        self.blocks = []
        self.start_block = None
        self.persistent = {}
        self.boxes = {}
        self.cell_holders = set()
        self.param_regs = {}
        self.upvalue_params = {}
        self.vararg_reg = None
        self.for_folds = {}
        self.loops = {}
        self.dom = {}
        self.ipdom = {}
        self.consumed = set()
        self.loop_stack = []
        self.boxed_rks = set()
        self.need_vararg_local = False


class Fold:
    pass


def _collect_factory_starts(top, ctx):
    res = {}
    for block in all_blocks(top["root"]):
        for n in walk_all(block):
            if n.kind == "call" and n.func.kind == "var" and n.func.name in ctx.h.factories:
                if n.args and n.args[0].kind == "number":
                    kind, arity, _f = ctx.h.factories[n.func.name]
                    res[float(int(n.args[0].value))] = (n.func.name, kind, arity)
    if top["entry_factory"]:
        kind, arity, _f = ctx.h.factories.get(top["entry_factory"], ("vararg", None, None))
        res[float(top["start_id"])] = (top["entry_factory"], kind, arity)
    return res


def _build_raw_blocks(top, ctx):
    ci = ctx.ci
    ranges = _collect_ranges(ci.dispatch_if, ctx.pos_name)
    blocks = []
    for lo, hi, node in ranges:
        bi = CfgBlock(None, lo, hi, node)
        blocks.append(bi)
    return blocks


def _pos_rhs_numbers_in_block(node, ctx):
    out = set()
    pos_exprs = []
    defs = {}
    for st in node.stmts:
        if st.kind == "assign":
            for t, e in zip(st.targets, st.exprs):
                if t.kind == "var" and t.name == ctx.pos_name:
                    pos_exprs.append(e)
                rk = _reg_target_key(t, ctx)
                if rk is not None and e.kind == "number":
                    defs[rk] = e.value
    for e in pos_exprs:
        for n in walk_all(e):
            if n.kind == "number" and float(n.value).is_integer():
                out.add(float(n.value))
            rk = _reg_key(n, ctx)
            if rk is not None and rk in defs:
                out.add(float(defs[rk]))
    return out


def _resolve_bids(blocks, known_ids, ctx):
    # Adjacent dispatch bounds are midpoints of consecutive block ids:
    # bound = (id_i + id_{i+1}) / 2  =>  id_{i+1} = 2*bound - id_i.
    # Propagate from anchor ids (group start / factory starts are exact).
    bounds = sorted({bi.lo for bi in blocks if bi.lo != float("-inf")} |
                    {bi.hi for bi in blocks if bi.hi != float("inf")})
    # map each block to index range
    anchors = {}
    for bi in blocks:
        cands = [i for i in known_ids if bi.lo < i < bi.hi]
        if len(cands) == 1:
            anchors[bi.uid] = cands[0]
    # propagate: sort blocks by lo
    ordered = sorted(blocks, key=lambda b: b.lo)
    # assign from anchors outward using bounds between consecutive blocks
    idx_of = {bi.uid: i for i, bi in enumerate(ordered)}
    ids = dict(anchors)
    starts = [i for i, bi in enumerate(ordered) if bi.uid in anchors]
    for si in starts:
        # forward
        cur_id = ids[ordered[si].uid]
        for j in range(si, len(ordered) - 1):
            bound = ordered[j].hi
            if bound == float("inf"):
                break
            nxt = 2 * bound - cur_id
            if float(nxt).is_integer():
                if ordered[j+1].uid not in ids:
                    ids[ordered[j+1].uid] = float(nxt)
                cur_id = float(nxt)
        # backward
        cur_id = ids[ordered[si].uid]
        for j in range(si, 0, -1):
            bound = ordered[j].lo
            if bound == float("-inf"):
                break
            prv = 2 * bound - cur_id
            if float(prv).is_integer():
                if ordered[j-1].uid not in ids:
                    ids[ordered[j-1].uid] = float(prv)
                cur_id = float(prv)
    for bi in blocks:
        if bi.uid in ids:
            bi.bid = float(ids[bi.uid])
    # fallback for still-unresolved: unique known in range
    for bi in blocks:
        if bi.bid is None:
            cands = [i for i in known_ids if bi.lo < i < bi.hi]
            if len(cands) == 1:
                bi.bid = cands[0]
    return blocks


def _block_by_id(blocks):
    return {bi.bid: bi for bi in blocks if bi.bid is not None}


def _split_pos_expr(expr):
    if expr.kind == "number" and float(expr.value).is_integer():
        return [(None, float(expr.value))]
    if expr.kind == "binop" and expr.op == "or":
        left = _split_and(expr.left)
        right = _split_pos_expr(expr.right)
        return left + right
    if expr.kind == "binop" and expr.op == "and":
        return _split_and(expr)
    return [("unknown", expr)]


def _split_and(expr):
    if expr.kind == "binop" and expr.op == "and":
        parts = []
        cur = expr
        while cur.kind == "binop" and cur.op == "and":
            parts.append(cur.right)
            cur = cur.left
        parts.append(cur)
        parts.reverse()
        last = parts[-1]
        if last.kind == "number" and float(last.value).is_integer():
            conds = parts[:-1]
            if not conds:
                return [(None, float(last.value))]
            cond = conds[0]
            for c in conds[1:]:
                cond = N("binop", op="and", left=cond, right=c)
            return [(cond, float(last.value))]
        return [("unknown", expr)]
    if expr.kind == "number" and float(expr.value).is_integer():
        return [(None, float(expr.value))]
    return [("unknown", expr)]


def _const_prop_pos(block_stmts, ctx):
    defs = {}
    pos_expr = None
    for st in block_stmts:
        if st.kind == "assign":
            for t, e in zip(st.targets, st.exprs):
                if t.kind == "var" and t.name == ctx.pos_name:
                    e2 = clone(e)
                    if pos_expr is not None:
                        def _repl_pos(node, _pe=pos_expr):
                            if node.kind == "var" and node.name == ctx.pos_name:
                                return clone(_pe)
                            return None
                        from .nodes import transform as _tr2
                        e2 = _tr2(e2, _repl_pos)
                    _subst_reg_reads(e2, defs, ctx)
                    pos_expr = e2
                    continue
                rk = _reg_target_key(t, ctx)
                if rk is not None:
                    if _is_pure_expr(e, ctx, defs):
                        defs[rk] = clone(e)
                    else:
                        defs.pop(rk, None)
        elif st.kind == "compound":
            rk = _reg_target_key(st.target, ctx)
            if rk is not None:
                defs.pop(rk, None)
    return pos_expr


def _subst_reg_reads(expr, defs, ctx):
    if not defs:
        return expr
    def repl(node):
        rk = _reg_key(node, ctx)
        if rk is not None and rk in defs:
            return clone(defs[rk])
        return None
    from .nodes import transform as _tr
    return _tr(expr, repl)


def _is_pure_expr(e, ctx, defs):
    if e.kind in ("number", "string", "bool", "nil"):
        return True
    if e.kind == "var":
        rk = _reg_key(e, ctx)
        return rk is not None and rk in defs
    if e.kind == "binop":
        return _is_pure_expr(e.left, ctx, defs) and _is_pure_expr(e.right, ctx, defs)
    if e.kind == "unop":
        return _is_pure_expr(e.expr, ctx, defs)
    if e.kind == "index":
        return _is_pure_expr(e.base, ctx, defs) and _is_pure_expr(e.index, ctx, defs)
    return False


def _raw_edges(bi, blocks_by_id, ctx, start_id):
    pos_expr = _const_prop_pos(bi.node.stmts, ctx)
    edges = []
    if pos_expr is None:
        edges.append(Edge(None, None, "exit"))
        return edges
    ep = _split_pos_expr(pos_expr)
    for cond, tid in ep:
        if cond == "unknown":
            edges.append(Edge(None, None, "unknown"))
        elif cond is None:
            edges.append(Edge(tid, None, "jump"))
        else:
            edges.append(Edge(tid, cond, "cond"))
    return edges


def _stmts_assignments(stmts):
    for i, st in enumerate(stmts):
        if st.kind == "assign":
            for t, e in zip(st.targets, st.exprs):
                yield i, t, e


def _find_tonumber_triples(stmts, ctx):
    found = {}
    for _i, t, e in _stmts_assignments(stmts):
        rk = _reg_target_key(t, ctx)
        if rk is None:
            continue
        if e.kind == "binop" and e.op == "or":
            l, r = e.left, e.right
            if l.kind == "call" and r.kind == "call" and r.args and r.args[0].kind == "string":
                msg = r.args[0].value
                if b"initial value" in msg:
                    found["init"] = rk
                elif b"limit" in msg:
                    found["final"] = rk
                elif b"step" in msg:
                    found["increment"] = rk
    return found


def _has_edge_to(b, bid, ctx):
    if bid is None:
        return False
    for e in _raw_edges(b, None, ctx, None):
        if e.target_bid == bid:
            return True
    return False


def _detect_num_for(check_block, blocks_by_id, ctx, blocks):
    preds = [b for b in blocks if _has_edge_to(b, check_block.bid, ctx)]
    init_block = None
    triples = None
    for p in preds:
        tr = _find_tonumber_triples(p.node.stmts, ctx)
        if len(tr) == 3:
            init_block = p
            triples = tr
            break
    if init_block is None:
        return None
    current_rk = None
    for _i, t, e in _stmts_assignments(init_block.node.stmts):
        rk = _reg_target_key(t, ctx)
        if rk is not None and e.kind == "binop" and e.op == "-" \
           and _reg_key(e.left, ctx) == triples["init"] and _reg_key(e.right, ctx) == triples["increment"]:
            current_rk = rk
            break
    if current_rk is None:
        return None
    inc_ok = False
    for _i, t, e in _stmts_assignments(check_block.node.stmts):
        rk = _reg_target_key(t, ctx)
        if rk == current_rk and e.kind == "binop" and e.op == "+" \
           and {_reg_key(e.left, ctx), _reg_key(e.right, ctx)} == {current_rk, triples["increment"]}:
            inc_ok = True
            break
    if not inc_ok:
        return None
    edges = _raw_edges(check_block, blocks_by_id, ctx, None)
    if len(edges) != 2 or edges[0].cond is None:
        return None
    inner_bid = edges[0].target_bid
    final_bid = edges[1].target_bid
    inner_block = blocks_by_id.get(inner_bid)
    final_block = blocks_by_id.get(final_bid)
    if inner_block is None or final_block is None:
        return None
    var_rk = None
    alloc_candidate = None
    for st in inner_block.node.stmts[:6]:
        if st.kind == "assign":
            for t_i, t in enumerate(st.targets):
                rk = _reg_target_key(t, ctx)
                if rk is None or t_i >= len(st.exprs):
                    continue
                if _reg_key(st.exprs[t_i], ctx) == current_rk:
                    var_rk = rk
                    break
                if alloc_candidate is None and st.exprs[t_i].kind == "call" \
                   and len(st.targets) == 1:
                    alloc_candidate = rk
            if var_rk is not None:
                break
    if var_rk is None:
        var_rk = alloc_candidate
    if var_rk is None:
        return None
    f = Fold()
    f.kind = "numfor"
    f.check = check_block
    f.inner = inner_block
    f.final = final_block
    f.init_block = init_block
    f.init_rk = triples["init"]
    f.final_rk = triples["final"]
    f.increment_rk = triples["increment"]
    f.current_rk = current_rk
    f.var_rk = var_rk
    return f


def _detect_generic_for(check_block, blocks_by_id, ctx, blocks):
    call_assign = None
    for st in check_block.node.stmts:
        if st.kind == "assign" and len(st.exprs) == 1 and st.exprs[0].kind == "call":
            call_assign = st
            break
    if call_assign is None:
        return None
    e = call_assign.exprs[0]
    if len(e.args) != 2:
        return None
    iter_rk = _reg_key(e.func, ctx)
    if iter_rk is None:
        return None
    state_rk = _reg_key(e.args[0], ctx)
    ctrl_rk = _reg_key(e.args[1], ctx)
    if state_rk is None or ctrl_rk is None:
        return None
    targets = [_reg_target_key(t, ctx) for t in call_assign.targets]
    if not targets or targets[0] != ctrl_rk:
        return None
    var_rks = targets[1:]
    edges = _raw_edges(check_block, blocks_by_id, ctx, None)
    if len(edges) != 2 or edges[0].cond is None:
        return None
    body_bid = edges[0].target_bid
    final_bid = edges[1].target_bid
    body_block = blocks_by_id.get(body_bid)
    final_block = blocks_by_id.get(final_bid)
    if body_block is None or final_block is None:
        return None
    preds = [b for b in blocks if _has_edge_to(b, check_block.bid, ctx)
             and b is not check_block]
    init_block = None
    for p in preds:
        defs = set()
        for _i, t, _e in _stmts_assignments(p.node.stmts):
            rk = _reg_target_key(t, ctx)
            if rk is not None:
                defs.add(rk)
        if {iter_rk, state_rk, ctrl_rk} <= defs:
            init_block = p
            break
    if init_block is None and preds:
        init_block = preds[0]
    f = Fold()
    f.kind = "genericfor"
    f.check = check_block
    f.inner = body_block
    f.final = final_block
    f.init_block = init_block
    f.iter_rk = iter_rk
    f.state_rk = state_rk
    f.ctrl_rk = ctrl_rk
    f.var_rks = var_rks
    return f


def _detect_folds(blocks, blocks_by_id, ctx):
    folds = {}
    for bi in blocks:
        if bi.bid is None:
            continue
        f = _detect_num_for(bi, blocks_by_id, ctx, blocks)
        if f is None:
            f = _detect_generic_for(bi, blocks_by_id, ctx, blocks)
        if f is not None:
            folds[bi.uid] = f
    return folds


def _detect_cell_holders(blocks, ctx):
    holders = set()
    for bi in blocks:
        for st in bi.node.stmts:
            for n in walk_all(st):
                if n.kind == "index" and ctx.upvalues_table_name and n.base.kind == "var" \
                   and n.base.name == ctx.upvalues_table_name:
                    rk = _reg_key(n.index, ctx)
                    if rk is not None:
                        holders.add(rk)
            if st.kind == "assign":
                for t, e in zip(st.targets, st.exprs):
                    rk = _reg_target_key(t, ctx)
                    if rk is not None and e.kind == "call" and ctx.alloc_name \
                       and e.func.kind == "var" and e.func.name == ctx.alloc_name:
                        holders.add(rk)
                    if rk is not None and e.kind == "call" and ctx.free_name \
                       and e.func.kind == "var" and e.func.name == ctx.free_name:
                        holders.add(rk)
    return holders


def _group_reg_stats(blocks, ctx):
    writes = {}
    reads = {}
    for bi in blocks:
        seen_w = set()
        seen_r = set()
        for st in bi.node.stmts:
            if st.kind == "assign":
                for t, e in zip(st.targets, st.exprs):
                    rk = _reg_target_key(t, ctx)
                    if rk is not None:
                        seen_w.add(rk)
            for n in walk_all(st):
                rk = _reg_key(n, ctx)
                if rk is not None:
                    seen_r.add(rk)
        for rk in seen_w:
            writes.setdefault(rk, set()).add(bi.uid)
        for rk in seen_r:
            reads.setdefault(rk, set()).add(bi.uid)
    return writes, reads


def _param_setup_info(blocks, ctx, group):
    param_regs = {}
    upvalue_params = {}
    vararg_reg = None
    max_named = 0
    args_name = ctx.args_name
    for bi in blocks:
        for st in bi.node.stmts:
            if st.kind != "assign":
                continue
            for t, e in zip(st.targets, st.exprs):
                rk = _reg_target_key(t, ctx)
                if t.kind == "index" and ctx.upvalues_table_name and t.base.kind == "var" \
                   and t.base.name == ctx.upvalues_table_name:
                    idrk = _reg_key(t.index, ctx)
                    if idrk is not None and e.kind == "index" and e.base.kind == "var" \
                       and e.base.name == args_name and e.index.kind == "number":
                        upvalue_params[idrk] = int(e.index.value)
                        max_named = max(max_named, int(e.index.value))
                    continue
                if rk is None:
                    continue
                if e.kind == "var" and e.name == args_name:
                    vararg_reg = rk
                    continue
                if e.kind == "index" and e.base.kind == "var" and e.base.name == args_name \
                   and e.index.kind == "number":
                    idx = int(e.index.value)
                    param_regs[rk] = idx
                    max_named = max(max_named, idx)
                    continue
                if e.kind == "call" and ctx.pack_name and e.func.kind == "var" \
                   and e.func.name == ctx.pack_name and e.args:
                    a0 = e.args[0]
                    if a0.kind == "call" and len(a0.args) == 2 and a0.args[0].kind == "number" \
                       and a0.args[1].kind == "call":
                        vararg_reg = rk
                        continue
    for rk in upvalue_params:
        param_regs.pop(rk, None)
    group.param_regs = param_regs
    group.upvalue_params = upvalue_params
    group.vararg_reg = vararg_reg
    group.named_count = max_named
    return group


class Mapping:
    def __init__(self, ctx, group):
        self.ctx = ctx
        self.group = group
        self.persistent = group.persistent
        self.boxes = group.boxes
        self.cell_holders = group.cell_holders
        self.param_regs = group.param_regs
        self.upvalue_params = group.upvalue_params
        self.vararg_reg = group.vararg_reg
        self.entry_cells = group.entry_cells
        self.outer_param_globals = ctx.outer_param_globals
        self.pool_binding_id = ctx.pool_binding_id
        self.pool_values = ctx.pool_values
        self.named_count = group.named_count
        self.vararg_local = None
        self.vararg_local_n = None
        self.pack_tables = {}

    def content_expr(self, rk):
        if rk in self.upvalue_params:
            idx = self.upvalue_params[rk]
            return self._entry_content(idx, rk)
        if rk in self.param_regs:
            return N("var", name=self._param_name(self.param_regs[rk]))
        if self.vararg_reg is not None and rk == self.vararg_reg:
            return N("var", name=self.vararg_local or "_va")
        if rk in self.boxes:
            return N("index", base=N("var", name=self.boxes[rk]), index=N("number", value=1.0))
        name = self.persistent.get(rk)
        if name:
            return N("var", name=name)
        return N("var", name=f"_reg_{rk[1]}")

    def content_target(self, rk):
        return self.content_expr(rk)

    def _param_name(self, idx):
        return self.persistent.get(("param", idx)) or f"arg{idx}"

    def _entry_content(self, idx, rk):
        if 1 <= idx <= len(self.entry_cells):
            ent = self.entry_cells[idx - 1]
            k = ent[0]
            if k == "plain":
                return N("var", name=ent[1])
            if k == "box":
                return N("index", base=N("var", name=ent[1]), index=N("number", value=1.0))
            if k == "alloc":
                if rk in self.boxes:
                    return N("index", base=N("var", name=self.boxes[rk]), index=N("number", value=1.0))
                nm = self.persistent.get(rk)
                return N("var", name=nm or f"_up_{rk[1]}")
            if k == "expr":
                return clone(ent[1])
        if rk in self.boxes:
            return N("index", base=N("var", name=self.boxes[rk]), index=N("number", value=1.0))
        nm = self.persistent.get(rk)
        return N("var", name=nm or f"_up_{rk[1]}")

    def alloc_stmt(self, rk):
        if rk in self.boxes:
            return N("assign", targets=[N("var", name=self.boxes[rk])],
                     exprs=[N("table", entries=[])])
        if rk in self.upvalue_params:
            return None
        return None


def _entry_from_expr(e, ctx, mapping):
    if e.kind == "call" and ctx.alloc_name and e.func.kind == "var" and e.func.name == ctx.alloc_name:
        return ("alloc",)
    if e.kind == "var":
        for rk, bn in mapping.boxes.items():
            if bn == e.name:
                return ("box", bn)
        return ("plain", e.name)
    if e.kind == "index" and e.index.kind == "number" and e.index.value == 1.0 and e.base.kind == "var":
        for rk, bn in mapping.boxes.items():
            if bn == e.base.name:
                return ("box", bn)
    return ("expr", clone(e))


def _fix_entries_indexes(node, ctx, mapping):
    # entriesTable[reg] -> content of the captured variable held in reg.
    # Must run before bottom-up substitution replaces the id register.
    if node is None or not ctx.upvalues_table_name:
        return node
    tn = ctx.upvalues_table_name

    def rec(n):
        if not hasattr(n, "kind"):
            return n
        if n.kind == "index" and n.base.kind == "var" and n.base.name == tn:
            if _is_upvals_param_index(n.index, ctx):
                # entries[currentUpvals[uid]] -> inherited entry content.
                # Must run before bottom-up substitution replaces K[uid]
                # with the entry cell, which would leave entries[cell].
                uid = int(n.index.index.value)
                return mapping._entry_content(uid, ("param", uid))
            if n.index.kind == "var":
                rk = _reg_key(n.index, ctx)
                if rk is not None and (rk in mapping.upvalue_params
                                       or rk in mapping.boxes
                                       or rk in mapping.persistent):
                    return mapping.content_expr(rk)
                # index var already substituted to a mapped persistent/box
                # name (e.g. by an outer group's substitution): reverse-lookup.
                nm = n.index.name
                for rk2, bn in mapping.boxes.items():
                    if bn == nm:
                        return mapping.content_expr(rk2)
                for rk2, pn in mapping.persistent.items():
                    if pn == nm and rk2 in mapping.upvalue_params:
                        return mapping.content_expr(rk2)
            return n
        for k, v in list(n.__dict__.items()):
            if k.startswith("_"):
                continue
            if hasattr(v, "kind"):
                n.__dict__[k] = rec(v)
            elif isinstance(v, list):
                n.__dict__[k] = [rec(x) if hasattr(x, "kind") else x for x in v]
        return n

    return rec(node)


def _subst_exprs(node, ctx, mapping, str_consts):
    if node is None:
        return node
    node = _fix_entries_indexes(node, ctx, mapping)

    def repl(e):
        pb = mapping.pool_binding_id
        if pb is not None and e.kind == "index":
            b = _binding_of(e.base) if e.base.kind == "var" else None
            if b is not None and b.id == pb and e.index.kind == "number":
                vals = mapping.pool_values
                i = int(e.index.value)
                if vals is not None and 1 <= i <= len(vals) and isinstance(vals[i-1], bytes):
                    return N("string", value=vals[i-1])
        if e.kind == "var":
            b = _binding_of(e)
            if b is not None and ctx.env_binding_id is not None and b.id == ctx.env_binding_id:
                return N("var", name="_ENV")
            if b is not None and b.id in mapping.outer_param_globals:
                return N("var", name=mapping.outer_param_globals[b.id])
            if e.name == ctx.args_name and mapping.vararg_reg is not None:
                return N("var", name=mapping.vararg_local or "_va")
            # fall through to register handling below
        rk = _reg_key(e, ctx)
        if rk is not None:
            if rk == mapping.vararg_reg:
                return None
            if rk in mapping.persistent or rk in mapping.boxes or rk in mapping.upvalue_params:
                return mapping.content_expr(rk)
            return None
        if e.kind == "index" and e.base.kind == "var" and e.base.name == ctx.args_name \
           and e.index.kind == "number":
            idx = int(e.index.value)
            if mapping.group.kind == "fixed" or idx <= mapping.named_count:
                if ("param", idx) in mapping.persistent:
                    return N("var", name=mapping.persistent[("param", idx)])
                return N("var", name=f"arg{idx}")
            li = idx - mapping.named_count
            return N("index", base=N("var", name=mapping.vararg_local or "_va"), index=N("number", value=float(li)))
        if _is_env_index(e, ctx):
            s = _env_key_str(e, ctx, str_consts, mapping)
            if s is not None:
                return N("var", name=s.decode("latin-1"))
            return None
        if e.kind == "index" and ctx.upvalues_table_name and e.base.kind == "var" \
           and e.base.name == ctx.upvalues_table_name:
            return _upvalue_read(e.index, ctx, mapping)
        if _is_upvals_param_index(e, ctx):
            return mapping._entry_content(int(e.index.value), ("param", int(e.index.value)))
        if e.kind == "call" and e.func.kind == "var" and ctx.call_function_name \
           and e.func.name == ctx.call_function_name:
            return _desugar_call_function2(e, ctx, mapping, str_consts)
        if e.kind == "call" and e.func.kind == "var" and ctx.pack_name \
           and e.func.name == ctx.pack_name:
            return _desugar_pack2(e, ctx, mapping)
        if e.kind == "call" and e.func.kind == "var" and ctx.unpack_packed_name \
           and e.func.name == ctx.unpack_packed_name:
            if e.args:
                tbl = e.args[0]
                _rkp = _reg_key(tbl, ctx)
                _hit = None
                if _rkp is not None:
                    _hit = mapping.pack_tables.get(_rkp)
                if _hit is None and tbl.kind == "var":
                    _hit = mapping.pack_tables.get(tbl.name)
                if _hit is not None:
                    return clone(_hit)
                rk0 = _reg_key(tbl, ctx)
                if rk0 is not None and rk0 == mapping.vararg_reg:
                    tn = mapping.vararg_local or "_va"
                    return N("call", func=N("var", name="unpack"),
                               args=[N("var", name=tn), N("number", value=1.0),
                                     N("var", name=mapping.vararg_local_n or "_van")])
                return N("call", func=N("var", name="unpack"),
                           args=[clone(tbl), N("number", value=1.0),
                                 N("index", base=clone(tbl), index=N("string", value=b"n"))])
            return clone(e)
        if e.kind == "call" and e.func.kind == "var" and e.func.name in ctx.h.factories:
            return _desugar_factory2(e, ctx, mapping)
        if e.kind == "call" and e.func.kind == "function" and len(e.func.params) == 3:
            nb = _try_native_bridge(e, ctx, mapping)
            if nb is not None:
                return nb
        return None

    from .nodes import transform as _tr
    _tr(node, repl)
    return node


def _upvalue_read(id_expr, ctx, mapping):
    rk = _reg_key(id_expr, ctx)
    if rk is not None:
        if rk in mapping.persistent or rk in mapping.boxes or rk in mapping.upvalue_params:
            return mapping.content_expr(rk)
        return None
    if _is_upvals_param_index(id_expr, ctx):
        idx = int(id_expr.index.value)
        return mapping._entry_content(idx, ("param", idx))
    return None


_REV_CACHE = {}


def _env_key_str(idx_node, ctx, str_consts, mapping):
    ix = idx_node.index
    if ix.kind == "string":
        return ix.value
    rk = _reg_key(ix, ctx)
    if rk is not None and rk in str_consts:
        return str_consts[rk]
    if ix.kind == "var":
        if ("reg", ix.name) in str_consts:
            return str_consts[("reg", ix.name)]
        # ix may already be mapped to a persistent var name
        for rk2, nm in mapping.persistent.items():
            if nm == ix.name and rk2 in str_consts:
                return str_consts[rk2]
    if ix.kind == "index" and ix.index.kind == "number" and ix.index.value == 1.0 \
            and ix.base.kind == "var":
        # key register already substituted to its box content box[1]:
        # reverse-lookup the box name to its register key
        for rk2, bn in mapping.boxes.items():
            if bn == ix.base.name and rk2 in str_consts:
                return str_consts[rk2]
    return None


def _desugar_call_function2(e, ctx, mapping, str_consts):
    if len(e.args) < 1:
        return clone(e)
    fexpr = e.args[0]
    rest = e.args[2:] if len(e.args) > 1 else []
    if fexpr.kind == "var":
        b = _binding_of(fexpr)
        if b is not None and mapping.outer_param_globals.get(b.id) == "getfenv":
            if not rest:
                return N("var", name="_ENV")
            if len(rest) == 1 and (rest[0].kind == "nil" or _is_number(rest[0], 1.0)):
                return N("var", name="_ENV")
    return N("call", func=clone(fexpr), args=[clone(a) for a in rest])


def _desugar_pack2(e, ctx, mapping):
    args = e.args
    entries = []
    if len(args) == 1 and args[0].kind == "call":
        tbl = N("table", entries=[
            N("entry", key=None, value=clone(args[0]), named=False),
        ])
        tbl._pack_of_call = True
        return tbl
    if len(args) == 1:
        rk = _reg_key(args[0], ctx)
        if rk is not None and rk == mapping.vararg_reg:
            t = N("table", entries=[
                N("entry", key=None, value=N("call", func=N("var", name="unpack"),
                    args=[N("var", name=mapping.vararg_local or "_va"), N("number", value=1.0),
                          N("var", name=mapping.vararg_local_n or "_van")]), named=False),
                N("entry", key=N("string", value=b"n"), value=N("var", name=mapping.vararg_local_n or "_van"), named=True),
            ])
            t._pack_of_call = True
            t._pack_vararg = True
            return t
    for a in args:
        entries.append(N("entry", key=None, value=clone(a), named=False))
    entries.append(N("entry", key=N("string", value=b"n"),
                     value=N("number", value=float(len(args))), named=True))
    t = N("table", entries=entries)
    t._pack_of_call = False
    t._pack_count = len(args)
    return t


def _desugar_factory2(e, ctx, mapping):
    if not e.args or e.args[0].kind != "number":
        return clone(e)
    start_id = float(int(e.args[0].value))
    entries_node = e.args[1] if len(e.args) > 1 else None
    entries = []
    if entries_node is not None and entries_node.kind == "table":
        for en in entries_node.entries:
            if en.key is None:
                entries.append(_entry_from_expr(en.value, ctx, mapping))
    kind, arity, _f = ctx.h.factories.get(e.func.name, (None, None, None))
    fn = N("function", params=[], vararg=False, body=N("block", stmts=[]))
    fn._cff_start = start_id
    fn._cff_kind = kind
    fn._cff_arity = arity
    fn._cff_entries = entries
    fn._cff_factory_name = e.func.name
    return fn


def _try_native_bridge(e, ctx, mapping):
    fn = e.func
    if len(fn.params) != 3 or len(e.args) != 3:
        return None
    proxy_p, env_p, values_p = fn.params
    result_expr = None
    for st in fn.body.stmts:
        if st.kind == "localdecl" and st.names and st.exprs:
            result_expr = st.exprs[0]
            break
        if st.kind == "return" and st.exprs:
            result_expr = st.exprs[0]
            break
    if result_expr is None:
        return None
    entries = []
    parg = e.args[0]
    if parg.kind == "call" and parg.args and parg.args[0].kind == "table":
        for en in parg.args[0].entries:
            if en.key is None:
                entries.append(_entry_from_expr(en.value, ctx, mapping))

    def entry_content(k):
        if 1 <= k <= len(entries):
            ent = entries[k]
            if ent[0] == "plain":
                return N("var", name=ent[1])
            if ent[0] == "box":
                return N("index", base=N("var", name=ent[1]), index=N("number", value=1.0))
            if ent[0] == "expr":
                return clone(ent[1])
            return clone(parg.args[0].entries[k-1].value)
        return None

    expr = clone(result_expr)

    def rec(node):
        if node.kind == "index" and node.base.kind == "var" and node.base.name == values_p \
           and node.index.kind == "index" and node.index.base.kind == "var" \
           and node.index.base.name == proxy_p and node.index.index.kind == "number":
            ce = entry_content(int(node.index.index.value))
            if ce is not None:
                return ce
        if node.kind == "index" and node.base.kind == "var" and node.base.name == env_p \
           and node.index.kind == "string":
            return N("var", name=node.index.value.decode("latin-1"))
        if node.kind == "var" and node.name == env_p:
            return N("var", name="_ENV")
        if node.kind == "index" and node.base.kind == "var" and node.base.name == proxy_p \
           and node.index.kind == "number":
            k = int(node.index.value)
            if 1 <= k <= len(entries):
                ent = entries[k-1]
                if ent[0] in ("plain", "box"):
                    return N("var", name=ent[1])
            return None
        return None

    from .nodes import transform as _tr
    _tr(expr, rec)
    _subst_exprs(expr, ctx, mapping, {})
    return expr


def _const_string_of(e, ctx, mapping):
    if e.kind == "string":
        return e.value
    if e.kind == "index" and e.index.kind == "number" and mapping.pool_binding_id is not None:
        b = _binding_of(e.base) if e.base.kind == "var" else None
        if b is not None and b.id == mapping.pool_binding_id:
            vals = mapping.pool_values
            i = int(e.index.value)
            if vals is not None and 1 <= i <= len(vals) and isinstance(vals[i-1], bytes):
                return vals[i-1]
    return None


def _desugar_block(bi, ctx, mapping, group):
    stmts = bi.node.stmts
    str_consts = dict(getattr(mapping, "group_str_consts", {}) or {})
    out = []
    for st in stmts:
        if st.kind == "assign":
            for t, e in zip(st.targets, st.exprs):
                rk = _reg_target_key(t, ctx)
                if rk is not None:
                    sv = _const_string_of(e, ctx, mapping)
                    if sv is not None:
                        str_consts[rk] = sv
        out.extend(_desugar_stmt(st, ctx, mapping, str_consts, group))
    out = _phase_b(out, ctx, mapping, group)
    for st in out:
        _subst_exprs(st, ctx, mapping, str_consts)
    out = _finalize_block_stmts(out, ctx, mapping, group)
    bi.stmts = out
    return out


def _desugar_stmt(st, ctx, mapping, str_consts, group):
    k = st.kind
    if k == "assign":
        return _desugar_assign(st, ctx, mapping, str_consts, group)
    if k == "compound":
        cp = st
        _subst_exprs(cp, ctx, mapping, str_consts)
        rk = _reg_target_key(cp.target, ctx)
        if rk is not None:
            cp.target = mapping.content_target(rk)
        elif _is_env_index(cp.target, ctx):
            s = _env_key_str(cp.target, ctx, str_consts, mapping)
            if s is not None:
                cp.target = N("var", name=s.decode("latin-1"))
        return [cp]
    _subst_exprs(st, ctx, mapping, str_consts)
    return [st]


def _desugar_assign(st, ctx, mapping, str_consts, group):
    targets = st.targets
    exprs = st.exprs
    if len(targets) == 1 and len(exprs) == 1:
        t, e = targets[0], exprs[0]
        rk = _reg_target_key(t, ctx)
        if rk is not None and e.kind == "call" and ctx.alloc_name \
           and e.func.kind == "var" and e.func.name == ctx.alloc_name:
            s = mapping.alloc_stmt(rk)
            return [s] if s is not None else []
        if rk is not None and e.kind == "call" and ctx.free_name \
           and e.func.kind == "var" and e.func.name == ctx.free_name:
            return []
        if rk is not None and rk in group.param_regs:
            if e.kind == "index" and e.base.kind == "var" and e.base.name == ctx.args_name:
                return []
        if rk is not None and group.vararg_reg == rk and e.kind == "call" \
           and ctx.pack_name and e.func.kind == "var" and e.func.name == ctx.pack_name:
            return []
    # vararg setup: varreg = args (whole table)
    if len(targets) == 1 and exprs[0].kind == "var" and exprs[0].name == ctx.args_name:
        rk0 = _reg_target_key(targets[0], ctx)
        if rk0 is not None and rk0 == group.vararg_reg:
            return []
    # param setup multi-assign: all targets param regs, all RHS args[i]
    if len(targets) == len(exprs) and targets and all(
            _reg_target_key(t, ctx) in group.param_regs for t in targets) and all(
            e.kind == "index" and e.base.kind == "var" and e.base.name == ctx.args_name
            for e in exprs):
        return []
    cp = st
    _orig_rks = [_reg_target_key(t, ctx) for t in cp.targets]
    _subst_exprs(cp, ctx, mapping, str_consts)
    for _rk0, _t0, _e0 in zip(_orig_rks, cp.targets, cp.exprs):
        if _e0.kind == "table" and getattr(_e0, "_pack_of_call", False):
            _pe = [en for en in _e0.entries if en.key is None]
            if _pe:
                if _rk0 is not None:
                    mapping.pack_tables[_rk0] = clone(_pe[0].value)
                if _t0.kind == "var":
                    mapping.pack_tables[_t0.name] = clone(_pe[0].value)
    new_targets = []
    new_exprs = []
    for t, e in zip(cp.targets, cp.exprs):
        if t.kind == "var" and t.name == ctx.ret_name:
            new_targets.append(t)
            new_exprs.append(e)
            continue
        if _is_env_index(t, ctx):
            s = _env_key_str(t, ctx, str_consts, mapping)
            if s is not None:
                new_targets.append(N("var", name=s.decode("latin-1")))
                new_exprs.append(e)
                continue
        rk = _reg_target_key(t, ctx)
        if rk is not None:
            if rk in group.cell_holders and rk not in group.param_regs:
                continue
            new_targets.append(mapping.content_target(rk))
            new_exprs.append(e)
            continue
        new_targets.append(t)
        new_exprs.append(e)
    if not new_targets:
        return []
    return [N("assign", targets=new_targets, exprs=new_exprs)]


def _phase_b(stmts, ctx, mapping, group):
    writes = {}
    for i, st in enumerate(stmts):
        if st.kind == "assign":
            for t in st.targets:
                rk = _reg_target_key(t, ctx)
                if rk is not None:
                    writes.setdefault(rk, []).append(i)
    reads = {}
    for i, st in enumerate(stmts):
        for n in walk_all(st):
            rk = _reg_key(n, ctx)
            if rk is not None:
                reads.setdefault(rk, []).append(i)
    inlineable = {}
    for rk, widx in writes.items():
        if rk in mapping.persistent or rk in group.cell_holders:
            continue
        if rk == ("reg", ctx.ret_name):
            continue
        if rk == group.vararg_reg:
            continue
        rlist = reads.get(rk, [])
        if len(widx) != 1:
            continue
        wi = widx[0]
        if any(r < wi for r in rlist):
            continue
        rhs = _single_write_rhs(stmts[wi], rk, ctx)
        if rhs is None:
            continue
        if len(rlist) > 1 and not _expr_pure(rhs):
            continue
        # safety: operand regs of rhs must not be rewritten between def and any read
        rhs_regs = set()
        for n in walk_all(rhs):
            r0 = _reg_key(n, ctx)
            if r0 is not None:
                rhs_regs.add(r0)
        unsafe = False
        if rhs_regs:
            for r_idx in rlist:
                for k in range(wi + 1, r_idx):
                    if stmts[k].kind == "assign":
                        for t in stmts[k].targets:
                            if _reg_target_key(t, ctx) in rhs_regs:
                                unsafe = True
                                break
                    if unsafe:
                        break
                if unsafe:
                    break
        if unsafe:
            continue
        inlineable[rk] = rhs
    if not inlineable:
        return stmts
    out = []
    for st in stmts:
        def repl(node):
            rk = _reg_key(node, ctx)
            if rk is not None and rk in inlineable:
                return clone(inlineable[rk])
            return None
        from .nodes import transform as _tr
        st = _tr(st, repl)
        out.append(st)
    res = []
    for st in out:
        if st.kind == "assign" and len(st.targets) == 1:
            rk = _reg_target_key(st.targets[0], ctx)
            if rk is not None and rk in inlineable:
                continue
        res.append(st)
    return res


def _single_write_rhs(st, rk, ctx):
    if st.kind != "assign":
        return None
    for i, t in enumerate(st.targets):
        if _reg_target_key(t, ctx) == rk:
            if i < len(st.exprs):
                return st.exprs[i]
            if st.exprs and i >= len(st.exprs):
                return None
    return None


def _expr_pure(e):
    if e is None:
        return True
    k = e.kind
    if k in ("nil", "bool", "number", "string", "var", "vararg"):
        return True
    if k == "binop":
        return _expr_pure(e.left) and _expr_pure(e.right)
    if k == "unop":
        return _expr_pure(e.expr)
    if k == "index":
        return _expr_pure(e.base) and _expr_pure(e.index)
    if k == "table":
        return all(_expr_pure(en.value) and (en.key is None or _expr_pure(en.key)) for en in e.entries)
    if k == "function":
        return True
    return False


def _persistent_names(mapping):
    names = set(mapping.persistent.values()) | set(mapping.boxes.values())
    return names


def _finalize_block_stmts(stmts, ctx, mapping, group):
    out = []
    for st in stmts:
        if st.kind == "assign" and len(st.targets) == 1 and len(st.exprs) == 1:
            t, e = st.targets[0], st.exprs[0]
            if t.kind == "var" and t.name == ctx.ret_name:
                out.append(_make_return_stmt(e, ctx, mapping))
                continue
            rk = _reg_target_key(t, ctx)
            if rk is not None and e.kind == "nil":
                continue
            if t.kind == "var" and e.kind == "nil" and t.name in _persistent_names(mapping):
                continue
        if st.kind == "assign" and len(st.targets) > 1:
            tg = []
            ex = []
            for t, e in zip(st.targets, st.exprs):
                if e.kind == "nil" and (_reg_target_key(t, ctx) is not None
                                        or (t.kind == "var" and t.name in _persistent_names(mapping))):
                    continue
                tg.append(t)
                ex.append(e)
            if not tg:
                continue
            if len(tg) != len(st.targets):
                st = N("assign", targets=tg, exprs=ex)
        out.append(st)
    return out


def _make_return_stmt(e, ctx, mapping):
    exprs = []
    if e.kind == "table":
        pos_entries = [en for en in e.entries if en.key is None]
        if getattr(e, "_pack_of_call", False):
            if pos_entries:
                exprs = [pos_entries[0].value]
        else:
            exprs = [en.value for en in pos_entries]
            if exprs:
                last = exprs[-1]
                if last.kind == "call" and last.func.kind == "var" and last.func.name == "unpack" \
                   and last.args and last.args[0].kind == "table" and getattr(last.args[0], "_pack_of_call", False):
                    inner_tbl = last.args[0]
                    pe = [en for en in inner_tbl.entries if en.key is None]
                    if pe:
                        exprs = exprs[:-1] + [pe[0].value]
    else:
        exprs = [e]
    return N("return", exprs=exprs)


def _compute_edges(bi, ctx):
    pos_expr = None
    kept = []
    for st in bi.stmts:
        if st.kind == "assign" and any(t.kind == "var" and t.name == ctx.pos_name for t in st.targets):
            for t, e in zip(st.targets, st.exprs):
                if t.kind == "var" and t.name == ctx.pos_name:
                    if pos_expr is not None:
                        def repl(node):
                            if node.kind == "var" and node.name == ctx.pos_name:
                                return clone(pos_expr)
                            return None
                        from .nodes import transform as _tr
                        e = _tr(clone(e), repl)
                    pos_expr = e
                else:
                    kept.append(N("assign", targets=[t], exprs=[e]))
            continue
        kept.append(st)
    bi.stmts = kept
    if pos_expr is None:
        return [Edge(EXIT, None, "exit")]
    ep = _split_pos_expr(pos_expr)
    edges = []
    for cond, tid in ep:
        if cond == "unknown":
            edges.append(Edge(EXIT, None, "exit"))
        elif cond is None:
            edges.append(Edge(tid, None, "jump"))
        else:
            edges.append(Edge(tid, cond, "cond"))
    return edges


def _compute_dominators(blocks, start):
    EXITUID = -1
    nodes = [b.uid for b in blocks] + [EXITUID]
    succ = {}
    pred = {u: set() for u in nodes}
    for b in blocks:
        ss = set()
        for e in b.edges:
            t = e.target
            if t is EXIT or t is None:
                ss.add(EXITUID)
            elif isinstance(t, CfgBlock):
                ss.add(t.uid)
        succ[b.uid] = ss
    succ[EXITUID] = set()
    for u, ss in succ.items():
        for v in ss:
            pred[v].add(u)
    dom = {u: set(nodes) for u in nodes}
    dom[start.uid] = {start.uid}
    changed = True
    order = [b.uid for b in blocks]
    while changed:
        changed = False
        for u in order:
            if u == start.uid:
                continue
            ps = [p for p in pred[u] if p != EXITUID]
            if not ps:
                continue
            new = set.intersection(*[dom[p] for p in ps]) if ps else set()
            new.add(u)
            if new != dom[u]:
                dom[u] = new
                changed = True
    pdom = {u: set(nodes) for u in nodes}
    pdom[EXITUID] = {EXITUID}
    changed = True
    while changed:
        changed = False
        for u in reversed(order):
            ss = list(succ[u])
            if not ss:
                new = {EXITUID, u}
            else:
                new = set.intersection(*[pdom[s] for s in ss])
                new.add(u)
            if new != pdom[u]:
                pdom[u] = new
                changed = True
    ipdom = {}
    for u in order:
        s = pdom[u] - {u}
        best = None
        for v in s:
            if best is None or len(pdom[v]) > len(pdom[best]):
                best = v
        ipdom[u] = best
    return dom, pdom, ipdom, succ, pred


def _natural_loop(header, latch, pred):
    loop = {header, latch}
    stack = [latch]
    while stack:
        u = stack.pop()
        for p in pred.get(u, ()):
            if p not in loop:
                loop.add(p)
                stack.append(p)
    return loop


def _classify_loops(blocks, dom, pred, folds_by_check):
    loops = {}
    for b in blocks:
        for e in b.edges:
            t = e.target
            if isinstance(t, CfgBlock) and t.uid in dom.get(b.uid, set()):
                loop_nodes = _natural_loop(t.uid, b.uid, pred)
                hdr = loops.get(t.uid)
                if hdr is None:
                    hdr = {"header": t, "latches": set(), "nodes": set()}
                    loops[t.uid] = hdr
                hdr["latches"].add(b.uid)
                hdr["nodes"] |= loop_nodes
    for uid, lp in loops.items():
        hdr = lp["header"]
        if uid in folds_by_check:
            lp["kind"] = "for"
            continue
        outs = hdr.edges
        if len(outs) == 1 and outs[0].cond is None:
            lp["kind"] = "repeat"
        else:
            lp["kind"] = "while"
    return loops


class Structurer:
    def __init__(self, group, blocks, by_uid):
        self.g = group
        self.blocks = blocks
        self.by_uid = by_uid
        self.loops = group.loops
        self.ipdom = group.ipdom
        self.folds = group.for_folds
        self.loop_stack = []
        self._repeat_header = None

    def target_uid(self, e):
        t = e.target
        if isinstance(t, CfgBlock):
            return t.uid
        return -1

    def run(self, start_block):
        stmts, _term = self.seq(start_block.uid, set())
        return stmts

    def seq(self, entry_uid, boundary):
        out = []
        cur = entry_uid
        while True:
            if cur == -1 or cur is None:
                return out, ("exit",)
            if cur in boundary:
                return out, ("fall", cur)
            blk = self.by_uid.get(cur)
            if blk is None:
                return out, ("exit",)
            if blk.uid in self.g.consumed:
                return out, ("fall", cur)
            self.g.consumed.add(blk.uid)
            if blk.uid in self.folds:
                fold = self.folds[blk.uid]
                out.extend(self._emit_for(fold, blk))
                cur = fold.final.uid
                continue
            lp = self.loops.get(blk.uid)
            if lp is not None and lp.get("kind") in ("while", "repeat"):
                stmts, nxt = self._emit_loop(blk, lp, boundary)
                out.extend(stmts)
                if nxt is None:
                    return out, ("exit",)
                cur = nxt
                continue
            out.extend(blk.stmts)
            if blk.stmts and blk.stmts[-1].kind == "return":
                return out, ("exit",)
            edges = blk.edges
            if not edges:
                return out, ("exit",)
            if len(edges) == 1 and edges[0].cond is None:
                tuid = self.target_uid(edges[0])
                act = self._loop_jump_action(tuid)
                if act == "break":
                    out.append(N("break"))
                    return out, ("dead",)
                if act == "continue":
                    out.append(N("continue"))
                    return out, ("dead",)
                if tuid == -1:
                    return out, ("exit",)
                if tuid in boundary:
                    return out, ("fall", tuid)
                cur = tuid
                continue
            # conditional edges: [(c1,T1),(c2,T2),...,(None,Tn)] or [(c,T),(None,F)]
            if len(edges) >= 2 and any(e.cond is not None for e in edges):
                # repeat latch checks (2-edge case)
                if len(edges) == 2:
                    cond = edges[0].cond
                    tuid = self.target_uid(edges[0])
                    fuid = self.target_uid(edges[1])
                    if self._repeat_header is not None and fuid == self._repeat_header \
                       and tuid != self._repeat_header:
                        return out, ("repeat", cond, tuid)
                    if self._repeat_header is not None and tuid == self._repeat_header:
                        return out, ("repeat", _negate(cond), fuid)
                    handled = self._try_loop_if(out, cond, tuid, fuid, boundary)
                    if handled is not None:
                        cur = handled
                        continue
                m = self.ipdom.get(blk.uid, -1)
                if m is not None and m not in boundary and m != -1:
                    nb = set(boundary) | {m}
                else:
                    nb = set(boundary)
                    m = -1
                out.append(self._emit_if_chain(blk, edges, nb, m, boundary))
                cur = m
                continue
            return out, ("exit",)

    def _loop_jump_action(self, tuid):
        if not self.loop_stack:
            return None
        top = self.loop_stack[-1]
        if tuid == top.get("header_uid"):
            return "continue"
        if tuid == top.get("exit_uid"):
            return "break"
        return None

    def _try_loop_if(self, out, cond, tuid, fuid, boundary):
        if not self.loop_stack:
            return None
        top = self.loop_stack[-1]
        hu, eu = top.get("header_uid"), top.get("exit_uid")
        if tuid == eu:
            out.append(N("if", cond=cond, body=N("block", stmts=[N("break")]), elseifs=[], elsebody=None))
            return fuid
        if fuid == eu:
            out.append(N("if", cond=_negate(cond), body=N("block", stmts=[N("break")]), elseifs=[], elsebody=None))
            return tuid
        if tuid == hu:
            out.append(N("if", cond=cond, body=N("block", stmts=[N("continue")]), elseifs=[], elsebody=None))
            return fuid
        if fuid == hu:
            out.append(N("if", cond=_negate(cond), body=N("block", stmts=[N("continue")]), elseifs=[], elsebody=None))
            return tuid
        return None

    def _emit_if_chain(self, blk, edges, nb, m, boundary):
        conds = [(e.cond, self.target_uid(e)) for e in edges]
        else_uid = None
        branches = []
        for c, tu in conds:
            if c is None:
                else_uid = tu
            else:
                branches.append((c, tu))
        def body_of(tu):
            if tu == m or tu == -1:
                return []
            b, _t = self.seq(tu, nb)
            return b
        if len(branches) == 1:
            c, tu = branches[0]
            if else_uid is None or else_uid == m:
                return N("if", cond=c, body=N("block", stmts=body_of(tu)), elseifs=[], elsebody=None)
            if tu == m:
                return N("if", cond=_negate(c), body=N("block", stmts=body_of(else_uid)), elseifs=[], elsebody=None)
            tbody = body_of(tu)
            fbody = body_of(else_uid)
            if not fbody:
                return N("if", cond=c, body=N("block", stmts=tbody), elseifs=[], elsebody=None)
            if not tbody:
                return N("if", cond=_negate(c), body=N("block", stmts=fbody), elseifs=[], elsebody=None)
            return N("if", cond=c, body=N("block", stmts=tbody), elseifs=[],
                     elsebody=N("block", stmts=fbody))
        # multi-branch: if/elseif/else
        first_c, first_t = branches[0]
        elseifs = []
        for c, tu in branches[1:]:
            elseifs.append({"cond": c, "body": N("block", stmts=body_of(tu))})
        elsebody = N("block", stmts=body_of(else_uid)) if (else_uid is not None and else_uid != m) else None
        if elsebody is not None and not elsebody.stmts:
            elsebody = None
        return N("if", cond=first_c, body=N("block", stmts=body_of(first_t)),
                 elseifs=elseifs, elsebody=elsebody)

    def _emit_loop(self, hdr_blk, lp, boundary):
        kind = lp["kind"]
        hdr_uid = hdr_blk.uid
        if kind == "while":
            prelude = list(hdr_blk.stmts)
            edges = hdr_blk.edges
            if len(edges) != 2:
                return prelude, -1
            cond = edges[0].cond
            tuid = self.target_uid(edges[0])
            fuid = self.target_uid(edges[1])
            body_uid = tuid if tuid in lp["nodes"] else fuid
            exit_uid = fuid if body_uid == tuid else tuid
            if body_uid == exit_uid:
                return prelude, exit_uid
            if body_uid != tuid:
                cond = _negate(cond)
            self.loop_stack.append({"header_uid": hdr_uid, "exit_uid": exit_uid, "kind": "while"})
            prev_rep = self._repeat_header
            self._repeat_header = None
            body, _term = self.seq(body_uid, set(boundary) | {hdr_uid})
            self._repeat_header = prev_rep
            self.loop_stack.pop()
            # If the header prelude (emitted once before the loop) computes
            # values the condition reads, the condition goes stale after the
            # first iteration (and the cond register may be reused as scratch
            # in the body). Re-evaluate: while true do <prelude>; if not cond
            # then break end; body end.
            def _var_names(node):
                return {n.name for n in walk_all(node) if n.kind == "var"}

            def _assigned_names(stmts):
                s = set()
                for st in stmts:
                    if st.kind == "assign":
                        for t in st.targets:
                            if t.kind == "var":
                                s.add(t.name)
                    elif st.kind == "localdecl":
                        s.update(st.names)
                return s

            needed = _var_names(cond)
            changed = True
            while changed:
                changed = False
                for st in prelude:
                    if _assigned_names([st]) & needed:
                        new_reads = _var_names(st) - needed
                        if new_reads:
                            needed |= new_reads
                            changed = True
            chain = [s for s in prelude if _assigned_names([s]) & needed]
            if chain and len(chain) < len(prelude):
                # partial chain: keep others as prelude, chain inside loop
                rest = [s for s in prelude if s not in chain]
            elif chain:
                rest = []
            else:
                rest = prelude
            if chain:
                inner = list(chain)
                inner.append(N("if", cond=_negate(cond),
                               body=N("block", stmts=[N("break")]),
                               elseifs=[], elsebody=None))
                inner.extend(body)
                node = N("while", cond=N("bool", value=True),
                         body=N("block", stmts=inner))
                return rest + [node], exit_uid
            node = N("while", cond=cond, body=N("block", stmts=body))
            return prelude + [node], exit_uid
        else:
            prelude = list(hdr_blk.stmts)
            edges = hdr_blk.edges
            if len(edges) != 1:
                return prelude, -1
            body_uid = self.target_uid(edges[0])
            self.loop_stack.append({"header_uid": hdr_uid, "exit_uid": -2, "kind": "repeat"})
            prev_rep = self._repeat_header
            self._repeat_header = hdr_uid
            body, term = self.seq(body_uid, set(boundary) | {hdr_uid})
            self._repeat_header = prev_rep
            self.loop_stack.pop()
            if term and term[0] == "repeat":
                cond = term[1]
                exit_uid = term[2]
                node = N("repeat", body=N("block", stmts=body), cond=cond)
                return prelude + [node], exit_uid
            node = N("while", cond=N("bool", value=True), body=N("block", stmts=body))
            return prelude + [node], -1

    def _emit_for(self, fold, check_blk):
        exit_uid = fold.final.uid
        self.loop_stack.append({"header_uid": check_blk.uid, "exit_uid": exit_uid, "kind": "for"})
        prev_rep = self._repeat_header
        self._repeat_header = None
        body, _term = self.seq(fold.inner.uid, {check_blk.uid})
        self._repeat_header = prev_rep
        self.loop_stack.pop()
        if fold.kind == "numfor":
            node = N("fornum", var=fold.var_name,
                     init=clone(fold.init_expr), limit=clone(fold.final_expr),
                     step=clone(fold.increment_expr), body=N("block", stmts=body))
        else:
            node = N("forin", vars=list(fold.var_names),
                     exprs=[clone(e) for e in fold.expr_exprs],
                     body=N("block", stmts=body))
        return [node]


def _negate(cond):
    if cond.kind == "unop" and cond.op == "not":
        return cond.expr
    if cond.kind == "binop":
        flips = {"==": "~=", "~=": "==", "<": ">=", ">": "<=", "<=": ">", ">=": "<"}
        if cond.op in flips:
            return N("binop", op=flips[cond.op], left=cond.left, right=cond.right)
    if cond.kind == "bool":
        return N("bool", value=not cond.value)
    return N("unop", op="not", expr=cond)


def _reachable_blocks(start_block):
    seen = []
    vis = set()
    stack = [start_block]
    while stack:
        b = stack.pop()
        if b.uid in vis:
            continue
        vis.add(b.uid)
        seen.append(b)
        for e in b.edges:
            if isinstance(e.target, CfgBlock) and e.target.uid not in vis:
                stack.append(e.target)
    return seen


def _eliminate_empty_blocks(blocks, by_id, ctx):
    def resolve(b):
        seen = set()
        cur = b
        while isinstance(cur, CfgBlock) and not cur.stmts and len(cur.edges) == 1 \
              and cur.edges[0].cond is None:
            if cur.uid in seen:
                return EXIT
            seen.add(cur.uid)
            cur = cur.edges[0].target
        return cur
    empties = [b for b in blocks if not b.stmts and len(b.edges) == 1 and b.edges[0].cond is None]
    if not empties:
        return blocks
    empty_set = {id(b) for b in empties}
    for o in blocks:
        for e in o.edges:
            if isinstance(e.target, CfgBlock) and id(e.target) in empty_set:
                e.target = resolve(e.target)
    return [b for b in blocks if id(b) not in empty_set]


def _process_group_full(top, ctx, start_id, factory_name, kind_hint, arity_hint, entry_cells):
    group = GroupInfo(start_id, factory_name)
    group.kind = kind_hint
    group.arity = arity_hint
    group.entry_cells = entry_cells or []
    blocks_all = _build_raw_blocks(top, ctx)
    factory_starts = _collect_factory_starts(top, ctx)
    known_ids = set(factory_starts.keys())
    for bi in blocks_all:
        known_ids |= _pos_rhs_numbers_in_block(bi.node, ctx)
    _resolve_bids(blocks_all, known_ids, ctx)
    by_id = _block_by_id(blocks_all)
    start_block = by_id.get(group.start_id)
    if start_block is None:
        return None, group
    group.start_block = start_block

    for bi in blocks_all:
        bi.edges = _raw_edges(bi, by_id, ctx, group.start_id)
        for e in bi.edges:
            e.target = by_id.get(e.target_bid) if isinstance(e.target_bid, float) else EXIT

    reach_pre = _reachable_blocks(start_block)
    reach_pre_uids = {b.uid for b in reach_pre}
    folds_all = _detect_folds(blocks_all, by_id, ctx)
    folds = {u: f for u, f in folds_all.items() if f.check.uid in reach_pre_uids}
    group.cell_holders = _detect_cell_holders(reach_pre, ctx)
    _param_setup_info(reach_pre, ctx, group)
    if group.kind is None:
        group.kind = "vararg" if top["entry_factory"] == factory_name else "fixed"
    boxed_rks = set()
    for f in folds.values():
        if f.kind == "numfor":
            if f.var_rk in group.cell_holders:
                boxed_rks.add(f.var_rk)
        else:
            for rk in f.var_rks:
                if rk in group.cell_holders:
                    boxed_rks.add(rk)
    writes, reads = _group_reg_stats(blocks_all, ctx)
    reach = _reachable_blocks(start_block)
    reach_uids = {b.uid for b in reach}
    writes_r = {rk: (ws & reach_uids) for rk, ws in writes.items()}
    reads_r = {rk: (rs & reach_uids) for rk, rs in reads.items()}

    forced = set()
    forced |= set(group.param_regs.keys())
    forced |= set(group.upvalue_params.keys())
    forced |= group.cell_holders
    if group.vararg_reg is not None:
        forced.add(group.vararg_reg)
    for f in folds.values():
        if f.kind == "numfor":
            forced.update({f.init_rk, f.final_rk, f.increment_rk, f.current_rk})
        else:
            forced.update({f.iter_rk, f.state_rk, f.ctrl_rk})
            forced.update(f.var_rks)
    # count write statements per block for multi-write detection
    write_stmt_counts = {}
    for bi in reach:
        for st in bi.node.stmts:
            if st.kind == "assign":
                for t in st.targets:
                    rk = _reg_target_key(t, ctx)
                    if rk is not None:
                        write_stmt_counts[rk] = write_stmt_counts.get(rk, 0) + 1
    persistent_rks = set(forced)
    for rk in set(writes_r) | set(reads_r):
        ws = writes_r.get(rk, set())
        rs = reads_r.get(rk, set())
        if not ws:
            continue
        if len(ws) != 1:
            persistent_rks.add(rk)
            continue
        only_w = next(iter(ws))
        if rs - {only_w}:
            persistent_rks.add(rk)
            continue
        if write_stmt_counts.get(rk, 0) != 1:
            persistent_rks.add(rk)

    mapping_names = {}

    def fresh(hint):
        # Globally unique across nested groups: entry_cells reference parent
        # locals by name, so per-group v1/arg1 names would shadow-collide.
        return _fresh_name(hint)

    total_named = group.named_count
    param_name_by_idx = {}
    for idx in range(1, total_named + 1):
        param_name_by_idx[idx] = fresh("arg")
    for rk in sorted(persistent_rks, key=lambda r: (str(r[0]), str(r[1]))):
        if rk in boxed_rks:
            continue
        if rk in group.param_regs:
            mapping_names[rk] = param_name_by_idx.get(group.param_regs[rk], f"arg{group.param_regs[rk]}")
            continue
        if rk in group.upvalue_params:
            idx = group.upvalue_params[rk]
            ent = group.entry_cells[idx-1] if 1 <= idx <= len(group.entry_cells) else ("alloc",)
            if ent[0] == "alloc":
                mapping_names[rk] = fresh("up")
            continue
        if rk == group.vararg_reg:
            continue
        mapping_names[rk] = fresh("v")
    box_names = {}
    for rk in boxed_rks:
        if rk in group.upvalue_params:
            ent_idx = group.upvalue_params[rk]
            ent = group.entry_cells[ent_idx-1] if 1 <= ent_idx <= len(group.entry_cells) else ("alloc",)
            if ent[0] != "alloc":
                continue
        if rk in group.param_regs:
            continue
        box_names[rk] = fresh("box")
    for idx in range(1, total_named + 1):
        mapping_names[("param", idx)] = param_name_by_idx[idx]
    group.persistent = mapping_names
    group.boxes = box_names
    group.boxed_rks = boxed_rks

    mapping = Mapping(ctx, group)
    _gsc = {}
    _gsc_bad = set()
    _gsc_writes = {}
    for _bi in reach:
        for _st in _bi.node.stmts:
            if _st.kind == "assign":
                for _t, _e in zip(_st.targets, _st.exprs):
                    _rk = _reg_target_key(_t, ctx)
                    if _rk is not None:
                        _gsc_writes.setdefault(_rk, []).append(_e)
    for _rk, _exprs in _gsc_writes.items():
        _vals = set()
        _all_str = True
        for _e in _exprs:
            _sv = _const_string_of(_e, ctx, mapping)
            if _sv is None:
                _all_str = False
                break
            _vals.add(_sv)
        if _all_str and len(_vals) == 1:
            _gsc[_rk] = next(iter(_vals))
    mapping.group_str_consts = _gsc
    if group.vararg_reg is not None:
        mapping.vararg_local = _fresh_name("_va")
        mapping.vararg_local_n = _fresh_name("_van")
        group.need_vararg_local = True
        group.vararg_local_name = mapping.vararg_local
        group.vararg_local_n_name = mapping.vararg_local_n

    for bi in reach:
        _desugar_block(bi, ctx, mapping, group)
        bi.edges = _compute_edges(bi, ctx)
        for e in bi.edges:
            if isinstance(e.target_bid, float):
                e.target = by_id.get(e.target_bid, EXIT)
            else:
                e.target = EXIT
    group.blocks = reach
    blocks = reach

    _resolve_fold_exprs(group, folds, by_id, ctx, mapping)
    _eliminate_empty_blocks(blocks, by_id, ctx)

    dom, pdom, ipdom, succ, pred = _compute_dominators(blocks, start_block)
    group.dom = dom
    group.ipdom = ipdom
    folds_by_check_uid = {f.check.uid: f for f in folds.values() if f.check in blocks}
    loops = _classify_loops(blocks, dom, pred, folds_by_check_uid)
    group.loops = loops
    group.for_folds = {f.check.uid: f for f in folds.values()}

    by_uid = {b.uid: b for b in blocks}
    st = Structurer(group, blocks, by_uid)
    stmts = st.run(start_block)
    if stmts is None:
        return None, group
    return stmts, group


def _resolve_fold_exprs(group, folds, by_id, ctx, mapping):
    for f in folds.values():
        if f.kind == "numfor":
            f.init_expr = mapping.content_expr(f.init_rk)
            f.final_expr = mapping.content_expr(f.final_rk)
            f.increment_expr = mapping.content_expr(f.increment_rk)
            if f.var_rk in group.boxes:
                f.var_name = f"_{f.var_rk[1]}tmp"
                f.var_boxed = True
            else:
                f.var_name = mapping.persistent.get(f.var_rk) or f"v_{f.var_rk[1]}"
                f.var_boxed = False
            _fold_rewrite_numfor(f, group, mapping, ctx)
        else:
            f.expr_exprs = [mapping.content_expr(f.iter_rk),
                            mapping.content_expr(f.state_rk),
                            mapping.content_expr(f.ctrl_rk)]
            f.var_names = []
            for rk in [f.ctrl_rk] + list(f.var_rks):
                if rk in group.boxes:
                    f.var_names.append(f"_{rk[1]}tmp")
                else:
                    f.var_names.append(mapping.persistent.get(rk) or f"v_{rk[1]}")
            _fold_rewrite_genericfor(f, group, mapping, ctx)


def _fold_rewrite_numfor(f, group, mapping, ctx):
    cur_name = mapping.persistent.get(f.current_rk)
    init_name_node = mapping.content_expr(f.init_rk)
    inc_name_node = mapping.content_expr(f.increment_rk)
    if cur_name and f.init_block is not None:
        kept = []
        for st in f.init_block.stmts:
            if st.kind == "assign" and len(st.targets) == 1 and len(st.exprs) == 1 \
               and st.targets[0].kind == "var" and st.targets[0].name == cur_name \
               and st.exprs[0].kind == "binop" and st.exprs[0].op == "-" \
               and _nodes_equal_target(st.exprs[0].left, init_name_node) \
               and _nodes_equal_target(st.exprs[0].right, inc_name_node):
                continue
            kept.append(st)
        f.init_block.stmts = kept
    if f.init_block is not None:
        # Register-clearing assigns (reg = nil) in the init block would
        # clobber init/final/step values before the folded loop reads them.
        clear_contents = [mapping.content_expr(rk) for rk in
                          (f.init_rk, f.final_rk, f.increment_rk, f.current_rk, f.var_rk)]
        kept = []
        for st in f.init_block.stmts:
            if st.kind == "assign" and len(st.targets) == 1 and len(st.exprs) == 1 \
               and st.exprs[0].kind == "nil" \
               and any(_nodes_equal_target(st.targets[0], c) for c in clear_contents):
                continue
            kept.append(st)
        f.init_block.stmts = kept
    f.check.stmts = []
    inner = f.inner
    kept = []
    var_content = mapping.content_expr(f.var_rk)
    for st in inner.stmts:
        if st.kind == "assign":
            tg = []
            ex = []
            changed = False
            for t, e in zip(st.targets, st.exprs):
                if _reg_target_key(t, ctx) == f.current_rk or _nodes_equal_target(t, var_content):
                    # pair feeding loop var from current: drop
                    if _nodes_equal_target(t, var_content):
                        changed = True
                        continue
                tg.append(t)
                ex.append(e)
            if changed:
                if tg:
                    kept.append(N("assign", targets=tg, exprs=ex))
                continue
        kept.append(st)
    inner.stmts = kept
    if f.var_boxed:
        for blk in _loop_body_blocks(f):
            _replace_content_in_stmts(blk.stmts, var_content, f.var_name)


def _nodes_equal_target(a, b):
    if a.kind != b.kind:
        return False
    if a.kind == "var":
        return a.name == b.name
    if a.kind == "index":
        return _nodes_equal_target(a.base, b.base) and a.index.kind == "number" \
            and b.index.kind == "number" and a.index.value == b.index.value
    return False


def _replace_content_in_stmts(stmts, content, var_name):
    from .nodes import transform
    def repl(node):
        if _nodes_equal_target(node, content):
            return N("var", name=var_name)
        return None
    for st in stmts:
        transform(st, repl)


def _loop_body_blocks(f):
    """Blocks reachable from f.inner without passing through check/final."""
    seen = []
    seen_ids = set()
    stack = [f.inner]
    stop_ids = {id(f.check), id(f.final)}
    while stack:
        blk = stack.pop()
        if blk is None or id(blk) in seen_ids or id(blk) in stop_ids:
            continue
        if not hasattr(blk, "stmts"):
            continue
        seen_ids.add(id(blk))
        seen.append(blk)
        for e in getattr(blk, "edges", []) or []:
            tgt = getattr(e, "target", None)
            if tgt is not None and hasattr(tgt, "stmts"):
                stack.append(tgt)
    return seen


def _fold_rewrite_genericfor(f, group, mapping, ctx):
    f.check.stmts = []
    inner = f.inner
    if not f.var_rks:
        return
    first_rk = f.var_rks[0]
    first_content = mapping.content_expr(first_rk)
    kept = []
    for st in inner.stmts:
        if st.kind == "assign" and len(st.targets) == 1 and len(st.exprs) == 1:
            t, e = st.targets[0], st.exprs[0]
            if _nodes_equal_target(t, first_content):
                continue
        kept.append(st)
    inner.stmts = kept
    # Body reads/writes of loop-var contents must use the loop var itself
    # (for boxed vars the content is box[1], which the fold no longer feeds).
    # The body may span several CFG blocks beyond f.inner.
    region = _loop_body_blocks(f)
    for rk, vname in zip([f.ctrl_rk] + list(f.var_rks), f.var_names):
        content = mapping.content_expr(rk)
        for blk in region:
            _replace_content_in_stmts(blk.stmts, content, vname)


_NAME_COUNTER = [0]


def _fresh_name(hint):
    _NAME_COUNTER[0] += 1
    return f"{hint}{_NAME_COUNTER[0]}"


def _deobfuscate_top2(root, top):
    _NAME_COUNTER[0] = 0
    ctx = Ctx(top)
    ctx.outer_param_globals = {}
    h = top["helpers"]
    gmap = {}
    if h.env_var: gmap[h.env_var] = "_ENV"
    if h.getfenv_var: gmap[h.getfenv_var] = "getfenv"
    if h.setfenv_var: gmap[h.setfenv_var] = "setfenv"
    if h.tonumber_var: gmap[h.tonumber_var] = "tonumber"
    if h.error_var: gmap[h.error_var] = "error"
    if h.select_var: gmap[h.select_var] = "select"
    if h.unpack_var: gmap[h.unpack_var] = "unpack"
    if h.newproxy_var: gmap[h.newproxy_var] = "newproxy"
    if h.setmetatable_var: gmap[h.setmetatable_var] = "setmetatable"
    if h.getmetatable_var: gmap[h.getmetatable_var] = "getmetatable"
    outer = top["outer"]
    for pb in getattr(outer, "_param_bindings", []) or []:
        if pb.name in gmap:
            ctx.outer_param_globals[pb.id] = gmap[pb.name]
    ctx.pool_binding_id = None
    if top["pool_decl"] is not None:
        binds = getattr(top["pool_decl"], "_bindings", []) or []
        if binds:
            ctx.pool_binding_id = binds[0].id
    ctx.unpack_name_global = "unpack"

    entry_kind, entry_arity, _f = ctx.h.factories.get(top["entry_factory"], ("vararg", None, None))
    stmts, group = _process_group_full(top, ctx, float(top["start_id"]), top["entry_factory"],
                                       entry_kind, entry_arity, [])
    if stmts is None:
        return None
    stmts = _fill_nested_functions(stmts, top, ctx, set())
    prelude = _group_prelude(group, is_entry=True)
    return N("block", stmts=prelude + stmts)


def _group_prelude(group, is_entry=False):
    stmts = []
    if getattr(group, "need_vararg_local", False):
        stmts.append(N("localdecl", names=[getattr(group, "vararg_local_name", "_va")], exprs=[N("table", entries=[
            N("entry", key=None, value=N("vararg"), named=False)])]))
        stmts.append(N("localdecl", names=[getattr(group, "vararg_local_n_name", "_van")], exprs=[
            N("call", func=N("var", name="select"), args=[N("string", value=b"#"), N("vararg")])]))
    decl_names = []
    for rk, name in group.persistent.items():
        if rk[0] == "param":
            continue
        if rk in group.param_regs:
            continue
        if rk in group.upvalue_params:
            continue
        if name not in decl_names:
            decl_names.append(name)
    for rk, name in group.boxes.items():
        if name not in decl_names:
            decl_names.append(name)
    if decl_names:
        stmts.append(N("localdecl", names=decl_names, exprs=[]))
    # Initialize every box cell: some registers are dual-purposed (plain
    # value register in some blocks, cell-id register in others), so a
    # write to box[1] can precede the block's alloc() point.
    for rk, name in group.boxes.items():
        stmts.append(N("assign", targets=[N("var", name=name)],
                       exprs=[N("table", entries=[])]))
    return stmts


def _fill_nested_functions(stmts, top, ctx, seen_starts):
    if not stmts:
        return stmts
    holder = N("block", stmts=list(stmts))

    def visit(node):
        if node.kind == "function" and hasattr(node, "_cff_start"):
            sid = node._cff_start
            if sid in seen_starts:
                return None
            seen_starts.add(sid)
            kind = getattr(node, "_cff_kind", None)
            arity = getattr(node, "_cff_arity", None)
            entries = getattr(node, "_cff_entries", [])
            nstmts, ngroup = _process_group_full(top, ctx, sid, getattr(node, "_cff_factory_name", None),
                                                 kind, arity, entries)
            if nstmts is None:
                return None
            nstmts = _fill_nested_functions(nstmts, top, ctx, seen_starts)
            params = []
            for idx in range(1, ngroup.named_count + 1):
                params.append(ngroup.persistent.get(("param", idx), f"arg{idx}"))
            vararg = (kind != "fixed")
            prelude = _group_prelude(ngroup)
            node.params = params
            node.vararg = vararg
            node.body = N("block", stmts=prelude + nstmts)
            return None
        return None

    from .nodes import transform as _tr
    _tr(holder, visit)
    return holder.stmts


def apply(root):
    try:
        _analyze_safe(root)
        top = _match_top(root)
        if top is None:
            return False
        new_block = _deobfuscate_top2(root, top)
        if new_block is None:
            return False
        root.stmts = new_block.stmts
        return True
    except Exception:
        return False
