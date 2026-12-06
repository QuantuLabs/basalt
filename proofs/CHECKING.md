# Checking the wallet proofs

With the pinned inputs installed, run the wallet gate followed by the runtime bridge gate from the repository root.

```bash
bash proofs/scripts/check.sh && bash proofs-runtime/scripts/check.sh
```

Both gates run offline. The wallet gate builds the products consumed by the runtime bridge gate, including the Mathlib modules the bridge imports directly. It checks the dependency revisions, regenerates the core, instruction and verifier translations, builds the wallet and verifier modules with warnings as errors, and reports the transitive axioms of every declaration in both projects. The `../slh/proofs` Lake path uses the verifier sources in the same checkout and shares the pinned Aeneas and Mathlib dependencies.

The SHA-256 digests in `scripts/shell.sha256` identify the entrypoint, instruction handlers, Pinocchio adapter, core and receipt layout, plus the Cargo manifest and lockfile for both the core and the program. The verifier project pins its entire Rust source, including its hashing internals, in its own extraction manifest. The link proves the instruction-head and receipt length constants against that extraction.

## Reproduce the extraction

Use the Aeneas release `nightly-2026.11.25-fb44cb4`, its bundled Charon `0.1.324` (`695be3d6292e988eedd8afcb7a709146a0ff4f01`), Rust `nightly-2026-09-17`, and Lean `v4.36.0`. Put Lean and Lake on `PATH`. Set `AENEAS_BIN` to the directory containing the two translators or put that directory on `PATH`. Set `RUSTUP_HOME` if the pinned Rust installation uses a separate rustup directory.

```bash
bash proofs/scripts/link-aeneas.sh "$AENEAS_BIN/backends/lean"
bash proofs/scripts/extract.sh --check
bash proofs/scripts/check.sh && bash proofs-runtime/scripts/check.sh
```

The link helper verifies the backend source digest. Lake uses `proofs/.lake/packages` and the backend's compiled artifacts. An existing cache for the same source revisions and Lean version can be reused. Reused compiled files carry the provenance of that cache: the Git check covers tracked sources only. A run that serves as release evidence starts from a fresh checkout with empty dependency and build directories and a rustup home that does not hold the dated toolchain yet, as the hosted job does: rustup reuses a toolchain already installed under that name. The bootstrap and the link helpers take absolute paths. A fresh installation can use the bootstrap below.

`extract.sh` runs Charon on the locked core and program libraries with Cargo offline. Aeneas translates their reachable functions in a temporary build directory. Core roots include the decisions, codec, message builders, vault magic and FIPS context. The program roots are `entry::account_count`, `read_accounts`, `dispatch` and `fault`. The dispatcher reaches all eight handlers.

Charon includes the Rust bodies of `Option::filter` and `Option::and_then` used by the rent helper. Two library calls are modeled in `Basalt/EntryStd.lean`. `Result::ok` returns the successful payload or `None`. Slice-to-array equality uses the exact-length shared-array conversion and compares the resulting arrays on success. The linker checks the external names, resolves calls to the extracted core and checks the shared type and constant definitions. Both library models participate in the transitive axiom audit.

The default `--check` compares both `BasaltCore.lean` and `Basalt/Entry.lean` byte for byte. To record a source change, run `bash proofs/scripts/extract.sh --write`, inspect the diff, and run the complete check again.

## Clean Ubuntu 24.04

The workflow uses a fresh x86-64 runner, installs zstd, and frees runner tool space for the source build. Git, curl, rustup, Python 3, Perl's shasum and the native build tools come from the runner image. The hosted image and the distributor's `zstd` package are the platform this check trusts. For a separate Ubuntu checkout with those utilities installed, run the following in Bash.

```bash
export RUNNER_TEMP="$(mktemp -d)"
bash proofs/scripts/ci-setup.sh
aeneas_dir=$(dirname "$(find "$RUNNER_TEMP/aeneas" -type f -name aeneas -print -quit)")
export PATH="$RUNNER_TEMP/lean/bin:$aeneas_dir:$PATH"
cargo +nightly-2026-09-17 test --manifest-path core/Cargo.toml --offline --locked
bash proofs/scripts/check.sh && bash proofs-runtime/scripts/check.sh
```

### Downloads

| Input | Verification |
| --- | --- |
| The checkout action and repository revision selected by the event | Action commit `11d5960a326750d5838078e36cf38b85af677262` (release v4.4.0), read-only checkout |
| Ubuntu package metadata, `zstd` and its distribution dependencies | Ubuntu's signed apt indices and package hashes |
| [Lean 4.36.0 Linux x86-64 archive](https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst) | SHA-256 `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb` |
| [Aeneas and Charon Linux x86-64 archive](https://github.com/AeneasVerif/aeneas/releases/download/nightly-2026.11.25-fb44cb4/aeneas-linux-x86_64.tar.gz) | SHA-256 `5d67d93ed92c50f9d0206c96b437b48d59281c42b8a088512faa1326199d6b40`; Lean backend source digest `74e8db1e0d1479de100f7daf2b7e0f9c35c6b6317c9fae3b3a70664425cdb07e` |
| Rust distribution manifest for `nightly-2026-09-17` and its minimal Linux toolchain (rustc, cargo, rust-std), rust-src, rustc-dev and llvm-tools | Manifest SHA-256 `9cec46bc6224bd0ff346b0a01a951ba07f9ccb806f89842b897a5a182d0aaccd`. The bootstrap downloads the six component archives the manifest names, checks each against its SHA-256 there, and rustup installs from that local copy only. |
| Rust crates used by the verifier | Cargo fetches the versions and verifies the registry checksums in `slh/Cargo.lock` during bootstrap. |
| Git source objects for the packages below | Shallow fetch by full commit with object checking. Each checked-out revision and its tracked files are verified before the build. |

| Lake dependency | Pinned source commit |
| --- | --- |
| mathlib | [`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) |
| plausible | [`054b228ce0ac61d767c6e71ba73a24728f191b72`](https://github.com/leanprover-community/plausible/tree/054b228ce0ac61d767c6e71ba73a24728f191b72) |
| LeanSearchClient | [`4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9`](https://github.com/leanprover-community/LeanSearchClient/tree/4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9) |
| importGraph | [`8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0`](https://github.com/leanprover-community/import-graph/tree/8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0) |
| proofwidgets | [`2f0f3520daeac2d9310ff25b7a877a0e5cdaa203`](https://github.com/leanprover-community/ProofWidgets4/tree/2f0f3520daeac2d9310ff25b7a877a0e5cdaa203) |
| aesop | [`66ff77cf0c4c898799e4b94d14db55f7a02d0c5a`](https://github.com/leanprover-community/aesop/tree/66ff77cf0c4c898799e4b94d14db55f7a02d0c5a) |
| Qq | [`ff055a2fcc835935e0ae607339b455a5f5896b4b`](https://github.com/leanprover-community/quote4/tree/ff055a2fcc835935e0ae607339b455a5f5896b4b) |
| batteries | [`b4b25a3886a16daacaf6615c2eea7170a6e8f458`](https://github.com/leanprover-community/batteries/tree/b4b25a3886a16daacaf6615c2eea7170a6e8f458) |
| Cli | [`50810f72af7618bee62fe9800dc26e806c188703`](https://github.com/leanprover/lean4-cli/tree/50810f72af7618bee62fe9800dc26e806c188703) |

CI compiles the necessary import closure from these sources. ProofWidgets includes its JavaScript bundles and build traces at its pinned revision. The wallet core has no registry dependencies. All three translations run with Cargo offline after bootstrap. The build disables remote Lake caches and uses npm's offline setting. Local checking can reuse the matching compiled Mathlib and Aeneas artifacts.

## Kernel and source gates

`scan.py` enumerates owned Lean sources, including the audit code. The shared source policy rejects the listed proof shortcuts, including the forbidden declaration and native-evaluation forms, `warningAsError false` and `skipKernelTC`. The declaration audit separately checks the selected environment constants and their transitive axioms. The wallet gate and standalone verifier gate share the verifier’s source checks, including recognition of early-termination commands while allowing local pattern names. Both use the same declaration audit. The vendored dependency link and Lake build outputs are outside the owned-source sweep.

Lake builds every source module in the inventory, using `-DwarningAsError=true`, one Lean elaboration thread and an 8192 MiB Lean allocation limit for project modules. The Lake scheduler defaults to one thread locally. The hosted wallet-only job uses two scheduler threads. The hosted runtime job builds the wallet with one thread before checking the bridge.

The audit uses ordinary imports for traditional Lean modules and `import all` for Lean module-system files. It selects declarations by their defining module in the environment, including private names, generated recursors, definitions and the audit command's own declarations. `Lean.collectAxioms` runs on each selected constant in that same private environment. The audit rejects unsafe constants, implementation overrides and foreign implementations. The exception recognizes the multi-constructor parent, the `ctorIdx` and `ctorIdx._impl` names and the implementation’s object-tag body shape. An unsafe implementation must also be the override selected by the paired `ctorIdx` definition. Both are included in the axiom audit. The compiler also builds the verifier’s import-only façade. The Python driver recognizes the named `BasaltSlh` import-only façade, reports that classification and omits the façade from the Lean declaration-count query. Missing modules, an empty count for a selected declaration-bearing module, an owned axiom or opaque declaration, or a transitive axiom outside `propext`, `Classical.choice` and `Quot.sound` fail the check. Each `AUDIT` line names a declaration and its axiom dependencies. Each `COVERED` line reports its module's declaration count.

## Runtime bridge inventory

The bridge reads the wallet products built by the first gate and verifies the wallet, verifier and dependency source pins. Its scanner checks the exact 39-module Solanalib vendor manifest and discovers the bridge modules under `RuntimeBridge`. It compiles each module in import order with `-M8192 -j1` and warnings as errors. The same kernel audit enumerates declarations by defining module and enforces the wallet axiom allowlist. Each `COVERED` line gives a module's declaration count. The import-only runtime façade contributes zero.
