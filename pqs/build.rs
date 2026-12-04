use std::{env, path::PathBuf, process::Command};

fn run(command: &mut Command) {
    let status = command.status().expect("start the Solana platform tool");
    assert!(status.success(), "{command:?} exited with {status}");
}

fn main() {
    println!("cargo:rerun-if-changed=src/qsign.c");
    println!("cargo:rerun-if-changed=src/qsign.h");
    println!("cargo:rerun-if-env-changed=PQS_LLVM_BIN");
    if env::var("CARGO_CFG_TARGET_OS").as_deref() != Ok("solana") {
        return;
    }

    let llvm = PathBuf::from(
        env::var_os("PQS_LLVM_BIN").expect("set PQS_LLVM_BIN to the llvm/bin directory of platform-tools"),
    );
    let out = PathBuf::from(env::var_os("OUT_DIR").expect("Cargo OUT_DIR"));
    let object = out.join("qsign.o");
    run(Command::new(llvm.join("clang"))
        .args([
            "--target=sbpfv3-solana-solana",
            "-mcpu=v3",
            "-std=c99",
            "-ffreestanding",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-fstack-usage",
            "-DQSIGN_SBF",
            "-c",
            "src/qsign.c",
            "-o",
        ])
        .arg(&object));
    run(Command::new(llvm.join("llvm-ar"))
        .arg("crs")
        .arg(out.join("libqsign.a"))
        .arg(&object));
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=static=qsign");
}
