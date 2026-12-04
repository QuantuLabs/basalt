# PQS verifier snapshot

Sources copied from the verified local PQS revision `a5a50d8`. This is a
separately built program. The canonical SBPF v3 test ELF is 8,784 bytes with
SHA-256 `a4d5a8a1249b3b2ba44fb378cbaa68faeaee8ecb46659faadb176c2ff6ab331d`.

On the pinned LiteSVM corpus, the verifier accepted 128 fresh OpenSSL
signatures and one published BoringSSL signature. It rejected 17 invalid
inputs and a separate malformed opcode probe. The nearest-rank median on the
128 OpenSSL cases was 352,700 CU for
the signed legacy verifier transaction with its signature already staged.

The wallet binds this program's local fixture address in its withdrawal
intent. A public deployment requires the deployment address and executable
to be pinned through an independently reviewed release.

These figures are those of the standalone verifier at that revision. Its
build script, `scripts/build-sbf.sh`, is not part of this repository: that
line records how they were produced. The other commands run against the
unified wallet program built by `scripts/build.sh`.
Use the versions in the wallet quickstart. Generate the OpenSSL and NIST corpus
with [the conformance instructions](tests/CONFORMANCE.md). The optional
[published positive](tests/OFFICIAL_POSITIVE.md) adds an independent signature.

```sh
cargo fetch --locked --manifest-path bench/Cargo.toml
bash scripts/build-sbf.sh
bash scripts/benchmark.sh .work/vectors/conformance-new.tsv
bash scripts/check-host.sh .work/vectors/conformance-new.tsv
```

The measured min, median, nearest-rank p95 and max over the 128 OpenSSL
cases were 318,612, 352,700, 368,775 and 389,164 CU in signed verifier-only
transactions. [Raw verifier logs](bench/measurements/slh-verifier.jsonl)
