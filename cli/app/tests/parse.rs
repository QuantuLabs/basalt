use serde::Deserialize;
use std::process::Command;

#[derive(Deserialize)]
struct Case {
    argv: Vec<String>,
    stdout: String,
    stderr: String,
    exit_code: i32,
}

fn run(argv: &[String]) -> (String, String, i32) {
    let out = Command::new(env!("CARGO_BIN_EXE_basalt"))
        .args(argv)
        .env("HOME", "/nonexistent-basalt-home")
        .env_remove("BASALT_RPC")
        .output()
        .unwrap();
    let text = |b: Vec<u8>| String::from_utf8(b).unwrap();
    (
        text(out.stdout),
        text(out.stderr),
        out.status.code().unwrap(),
    )
}

const CLAIM_ROW: &str = "    claim               send the next payment in an installed plan\n";

/// The Python help with the Rust-only `import` row.
fn with_import(text: &str) -> String {
    text.replace(
        CLAIM_ROW,
        &format!("{CLAIM_ROW}    import              bring back a wallet key and a fee key from a backup\n"),
    )
}

#[test]
fn help_texts_match_the_python_client() {
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/vectors/help");
    let mut count = 0;
    for entry in std::fs::read_dir(dir).unwrap() {
        let path = entry.unwrap().path();
        let name = path.file_stem().unwrap().to_str().unwrap().to_string();
        let argv: Vec<String> = if name == "basalt" {
            vec!["--help".into()]
        } else {
            vec![name, "-h".into()]
        };
        assert_eq!(
            run(&argv),
            (
                with_import(&std::fs::read_to_string(&path).unwrap()),
                String::new(),
                0
            ),
            "{argv:?}"
        );
        count += 1;
    }
    assert_eq!(count, 11);
    let (out, _, code) = run(&["import".into(), "-h".into()]);
    assert!(out.starts_with("usage: basalt import ") && code == 0);
}

#[test]
fn argument_errors_match_the_python_client() {
    let cases: Vec<Case> = serde_json::from_str(include_str!("vectors/parse.json")).unwrap();
    for case in cases {
        if case.argv.is_empty() || !case.stderr.contains(": error: ") && case.exit_code != 0 {
            continue;
        }
        assert_eq!(
            run(&case.argv),
            (with_import(&case.stdout), case.stderr, case.exit_code),
            "{:?}",
            case.argv
        );
    }
}

#[test]
fn version_and_guided_start_without_a_terminal() {
    assert_eq!(
        run(&["--version".into()]),
        ("basalt 0.1.0\n".into(), String::new(), 0)
    );
    let (out, _, code) = run(&[]);
    assert!(
        out.starts_with("No wallet key yet.")
            && out.ends_with("\nRun basalt --network mainnet new to create your wallet.\n"),
        "{out}"
    );
    assert_eq!(code, 0);
    let (out, _, code) = run(&["--local".into()]);
    assert!(out.ends_with("\nRun basalt --local new to create your wallet.\n") && code == 0);
}
