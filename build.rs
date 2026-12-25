use std::env;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::process::Command;

fn copy_dir(source: &Path, destination: &Path) -> io::Result<()> {
    fs::create_dir_all(destination)?;
    for entry in fs::read_dir(source)? {
        let entry = entry?;
        let from = entry.path();
        let to = destination.join(entry.file_name());
        let file_type = entry.file_type()?;
        if file_type.is_dir() {
            copy_dir(&from, &to)?;
        } else if file_type.is_file() {
            fs::copy(&from, &to)?;
        }
    }
    Ok(())
}

fn main() {
    println!("cargo:rerun-if-changed=vendor/luajit");
    println!("cargo:rerun-if-changed=lua");
    println!("cargo:rerun-if-env-changed=PROMOTHERUS_LUAJIT");

    let manifest = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").unwrap_or_default());
    let out_dir = PathBuf::from(env::var_os("OUT_DIR").unwrap_or_default());
    let source = manifest.join("vendor/luajit");
    let staged = out_dir.join("luajit-src");
    let mut bundled_runtime = String::new();
    let external_runtime = env::var_os("PROMOTHERUS_LUAJIT").is_some();

    if !external_runtime {
        // Build in OUT_DIR so Cargo never leaves objects or binaries in the
        // source checkout. The source is small enough to copy for each build.
        if staged.exists() {
            if let Err(error) = fs::remove_dir_all(&staged) {
                println!("cargo:warning=could not clear staged LuaJIT: {error}");
            }
        }

        let copied = copy_dir(&source, &staged);
        let built: Result<std::process::ExitStatus, String> = match copied {
            Ok(()) => Command::new("make")
                .current_dir(&staged)
                .arg("-j2")
                .arg("BUILDMODE=static")
                .status()
                .map_err(|error| error.to_string()),
            Err(error) => Err(format!("could not stage LuaJIT: {error}")),
        };

        match built {
            Ok(status) if status.success() => {
                let runtime = staged.join("src/luajit");
                let destination = out_dir.join("luajit");
                match fs::copy(&runtime, &destination) {
                    Ok(_) => {
                        bundled_runtime = destination.to_string_lossy().into_owned();
                    }
                    Err(error) => println!("cargo:warning=could not copy LuaJIT: {error}"),
                }
            }
            Ok(status) => println!(
                "cargo:warning=LuaJIT build failed ({status}); the CLI will use an external LuaJIT if available"
            ),
            Err(error) => println!(
                "cargo:warning={error}; the CLI will use an external LuaJIT if available"
            ),
        }
    }

    let lua_root = manifest.join("lua");
    let generated = format!(
        "pub const BUNDLED_LUAJIT: &str = {:?};\npub const LUA_ROOT: &str = {:?};\n",
        bundled_runtime,
        lua_root.to_string_lossy()
    );
    if let Err(error) = fs::write(out_dir.join("runtime.rs"), generated) {
        panic!("could not write generated runtime configuration: {error}");
    }
}
