use std::env;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

mod generated {
    include!(concat!(env!("OUT_DIR"), "/runtime.rs"));
}

const USAGE: &str = "Usage: promotherusv2 <input.lua> [output.lua]\n\
\n\
Deobfuscate an obfuscated Lua file. Clean Lua is written to stdout when\n\
output.lua is omitted, or to output.lua when it is provided.";

fn usage_error(message: impl Into<String>) -> String {
    format!("{}\n\n{USAGE}", message.into())
}

fn parse_args() -> Result<Option<(PathBuf, Option<PathBuf>)>, String> {
    let mut args = env::args_os().skip(1);
    let Some(first) = args.next() else {
        return Err(usage_error("an input file is required"));
    };

    if first == OsStr::new("--help") || first == OsStr::new("-h") {
        println!("{USAGE}");
        return Ok(None);
    }
    if first == OsStr::new("--version") || first == OsStr::new("-V") {
        println!("promotherusv2 {}", env!("CARGO_PKG_VERSION"));
        return Ok(None);
    }
    if first.to_string_lossy().starts_with('-') {
        return Err(usage_error(format!(
            "unknown option: {}",
            first.to_string_lossy()
        )));
    }

    let input = PathBuf::from(first);
    let output = match args.next() {
        Some(value) if !value.to_string_lossy().starts_with('-') => Some(PathBuf::from(value)),
        Some(value) => {
            return Err(usage_error(format!(
                "unknown option: {}",
                value.to_string_lossy()
            )))
        }
        None => None,
    };
    if args.next().is_some() {
        return Err(usage_error("too many arguments"));
    }
    Ok(Some((input, output)))
}

fn find_on_path(name: &str) -> Option<PathBuf> {
    let path = env::var_os("PATH")?;
    for directory in env::split_paths(&path) {
        let candidate = directory.join(name);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

fn lua_runtime() -> Result<OsString, String> {
    if let Some(configured) = env::var_os("PROMOTHERUS_LUAJIT") {
        if configured.is_empty() {
            return Err("PROMOTHERUS_LUAJIT is empty".to_owned());
        }
        return Ok(configured);
    }

    if !generated::BUNDLED_LUAJIT.is_empty()
        && Path::new(generated::BUNDLED_LUAJIT).is_file()
    {
        return Ok(OsString::from(generated::BUNDLED_LUAJIT));
    }

    // A binary can be moved away from its Cargo build directory. Prefer a
    // sibling runtime, then the usual executable names on PATH.
    if let Ok(executable) = env::current_exe() {
        if let Some(directory) = executable.parent() {
            let sibling = directory.join("luajit");
            if sibling.is_file() {
                return Ok(sibling.into_os_string());
            }
        }
    }
    if let Some(runtime) = find_on_path("luajit") {
        return Ok(runtime.into_os_string());
    }
    if let Some(runtime) = find_on_path("lua") {
        return Ok(runtime.into_os_string());
    }

    Err("no LuaJIT runtime found; rebuild with a C compiler/make or set PROMOTHERUS_LUAJIT".to_owned())
}

fn lua_driver() -> Result<(PathBuf, PathBuf), String> {
    let bundled_root = Path::new(generated::LUA_ROOT);
    let bundled = bundled_root.join("driver.lua");
    if bundled.is_file() {
        return Ok((bundled, bundled_root.to_path_buf()));
    }
    let local_root = env::current_dir()
        .map(|directory| directory.join("lua"))
        .unwrap_or_default();
    let local = local_root.join("driver.lua");
    if local.is_file() {
        return Ok((local, local_root));
    }
    Err(format!(
        "deobfuscation sources were not found at {}",
        bundled.display()
    ))
}

fn run() -> Result<(), String> {
    let Some((input, output)) = parse_args()? else {
        return Ok(());
    };
    if !input.is_file() {
        return Err(format!("input file does not exist: {}", input.display()));
    }

    let runtime = lua_runtime()?;
    let (driver, lua_root) = lua_driver()?;
    let result = Command::new(runtime)
        .arg(driver)
        .arg(&input)
        .arg(lua_root)
        .stdin(Stdio::null())
        .output()
        .map_err(|error| format!("could not start LuaJIT: {error}"))?;

    if !result.status.success() {
        let diagnostics = String::from_utf8_lossy(&result.stderr);
        let diagnostics = diagnostics.trim();
        return Err(if diagnostics.is_empty() {
            format!("deobfuscation failed with status {}", result.status)
        } else {
            format!("deobfuscation failed: {diagnostics}")
        });
    }

    let clean = result.stdout;
    if let Some(destination) = output {
        fs::write(&destination, clean)
            .map_err(|error| format!("could not write {}: {error}", destination.display()))?;
    } else {
        let mut stdout = io::stdout().lock();
        stdout
            .write_all(&clean)
            .map_err(|error| format!("could not write stdout: {error}"))?;
        if !clean.is_empty() && !clean.ends_with(b"\n") {
            stdout
                .write_all(b"\n")
                .map_err(|error| format!("could not write stdout: {error}"))?;
        }
        stdout
            .flush()
            .map_err(|error| format!("could not flush stdout: {error}"))?;
    }
    Ok(())
}

fn main() {
    if let Err(error) = run() {
        eprintln!("promotherusv2: {error}");
        std::process::exit(1);
    }
}
