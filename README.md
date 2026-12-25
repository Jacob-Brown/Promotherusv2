# Promotherusv2

A command-line deobfuscator for Lua files protected by Prometheus/WeAreDevs
obfuscation. It reads a file and writes clean Lua, rather than executing the
input program.

## Build

```sh
cargo build --release
```

The build is dependency-free at the Rust crate level. It stages a bundled
LuaJIT runtime in Cargo's `OUT_DIR`; a C compiler and `make` are required for
that bundled runtime. Generated objects and binaries are not written into the
source checkout.

If you cannot build the bundled runtime, provide a LuaJIT executable through
`PROMOTHERUS_LUAJIT`:

```sh
PROMOTHERUS_LUAJIT=/path/to/luajit cargo run -- input.lua
```

## Usage

Write deobfuscated Lua to standard output:

```sh
target/release/promotherusv2 input.lua
```

Write it to a file instead:

```sh
target/release/promotherusv2 input.lua clean.lua
```

The input is only parsed and analysed. Diagnostics from the analysis runtime
are kept off stdout. `promotherusv2 --help` prints the command synopsis.

## Implementation

`src/main.rs` provides the file/stdout/output-file CLI. `lua/driver.lua` invokes
the static AST, control-flow, string-decryption, and VM-lifting passes in
`lua/src`. The pipeline never loads or executes the obfuscated input as Lua
code. The vendored pipeline omits the upstream terminal-bell hook, so the CLI
never starts unrelated shell commands.

The vendored components retain their upstream notices:

- [UnPromised](https://github.com/hutaoshusband/UnPromised), MIT license;
  see `lua/LICENSE`.
- [LuaJIT](https://luajit.org/), see `vendor/luajit/COPYRIGHT`.

The deobfuscator targets the Prometheus patterns handled by that pipeline; it
does not claim to recover arbitrary or intentionally malicious Lua programs.
