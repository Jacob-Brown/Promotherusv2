-- Static fixed-point deobfuscation pipeline.
-- The upstream terminal-bell hook is intentionally omitted: analysis must not
-- invoke shell commands or otherwise execute the input program.
local A = require("src.frontend.ast")
local F = require("src.frontend.fold")
local E = require("src.backend.emit")
local MS = require("src.passes.misc")
local CA = require("src.passes.ca")
local CF = require("src.passes.cff_cfg")
local EN = require("src.passes.enc")
local VL = require("src.passes.vm_lift")

local M = {}

local function ps(fn, ...)
  return fn(...)
end

function M.deobf_node(ast)
  local a = ast
  for _ = 1, 12 do
    local p = a
    a = ps(F.fold, a)
    a = ps(MS.inv_misc, a, F.fold, false)
    a = ps(MS.inv_pool, a)
    a = ps(CA.inv_ca, a)
    a = ps(CF.inv_cff, a, F.fold, 1)
    a = ps(EN.inv_enc, a)
    a = ps(MS.inv_pool, a)
    a = ps(VL.inv_vm, a, true)
    a = ps(F.fold, a)
    a = ps(MS.inv_misc, a, F.fold, false)
    a = ps(VL._sugar_expr, a)
    if A.eq(a, p) then
      break
    end
  end
  a = ps(F.fold, a)
  a = ps(MS.inv_misc, a, F.fold, true)
  a = ps(VL._sugar_expr, a)
  return ps(F.fold, a)
end

function M.deobf_ast(src)
  return M.deobf_node(A.parse(src))
end

function M.deobf(src)
  return E.emit(M.deobf_ast(src))
end

return M
