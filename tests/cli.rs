use std::fs;
use std::process::Command;

#[test]
fn file_input_supports_stdout_and_output_file() {
    let directory = std::env::temp_dir().join(format!(
        "promotherusv2-cli-test-{}",
        std::process::id()
    ));
    fs::create_dir_all(&directory).expect("create test directory");
    let input = directory.join("input.lua");
    let output_file = directory.join("clean.lua");
    fs::write(&input, "print(\"hello\")\n").expect("write test input");

    let stdout_result = Command::new(env!("CARGO_BIN_EXE_promotherusv2"))
        .arg(&input)
        .output()
        .expect("run CLI for stdout");
    assert!(
        stdout_result.status.success(),
        "CLI failed: {}",
        String::from_utf8_lossy(&stdout_result.stderr)
    );
    assert_eq!(stdout_result.stdout, b"print(\"hello\")\n");
    assert!(stdout_result.stderr.is_empty());

    let file_result = Command::new(env!("CARGO_BIN_EXE_promotherusv2"))
        .arg(&input)
        .arg(&output_file)
        .output()
        .expect("run CLI for output file");
    assert!(
        file_result.status.success(),
        "CLI failed: {}",
        String::from_utf8_lossy(&file_result.stderr)
    );
    assert!(file_result.stdout.is_empty());
    assert!(file_result.stderr.is_empty());
    assert_eq!(fs::read(&output_file).expect("read clean output"), b"print(\"hello\")");

    fs::remove_dir_all(directory).expect("remove test directory");
}
