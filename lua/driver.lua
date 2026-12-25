-- Static deobfuscation driver. The input is parsed and transformed, never executed.
local input_path = arg[1]
local lua_root = arg[2]
if not input_path or not lua_root then
  io.stderr:write("driver usage: driver.lua <input.lua> <lua-root>\n")
  os.exit(2)
end

package.path = lua_root .. "/?.lua;" .. lua_root .. "/?/init.lua;" .. package.path

local ok, result = pcall(function()
  local pipeline = require("src.pipeline.deobf")

  local file, open_error = io.open(input_path, "rb")
  if not file then
    error(open_error or ("could not open " .. input_path), 0)
  end
  local source = file:read("*a")
  file:close()
  if not source then
    error("could not read " .. input_path, 0)
  end

  local clean = pipeline.deobf(source)
  io.write(clean)
  return true
end)

if not ok then
  io.stderr:write("promotherusv2: " .. tostring(result) .. "\n")
  os.exit(1)
end
