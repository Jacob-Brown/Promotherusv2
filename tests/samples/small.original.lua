local greeting = "Hello"
local function add(a, b)
  return a + b
end
local total = add(2, 3)
if total > 4 then
  print(greeting .. ", World! total=" .. total)
else
  print("small")
end
for i = 1, 3 do
  print(i)
end
local t = {x = 10, y = 20}
print(t.x + t.y)
