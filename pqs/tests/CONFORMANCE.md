# SLH-DSA-SHA2-128s conformance corpus

From the repository root, fetch the two official JSON files at the pinned
commit, then generate a fresh cohort with OpenSSL 3.6.4 or compatible tooling.

```sh
commit=203f667c26e10a1be89dfe8da7a54498fde2d848
acvp=".work/vectors/$commit"
url="https://raw.githubusercontent.com/usnistgov/ACVP-Server/$commit/gen-val/json-files/SLH-DSA-sigVer-FIPS205"
mkdir -p "$acvp"
curl -fsSI --max-time 5 "$url/prompt.json"
for file in prompt expectedResults; do
  curl -fsS --max-time 60 "$url/$file.json" -o "$acvp/$file.json" || break
done
python3 -B tests/conformance_corpus.py --acvp-dir "$acvp" --samples 128 \
  --output .work/vectors/conformance-new.tsv
```

Use `--samples 0` for the official-only TSV. Use `--openssl` and
`--openssl-prefix` to select the OpenSSL executable and matching headers and
library. The generator checks both pinned JSON hashes, signs test messages
using ephemeral OpenSSL keys, checks OpenSSL verdicts, and runs the C host
verifier on the TSV and the two wrong-length public-key controls. It prints
oracle counts and the TSV SHA-256. A host mismatch exits nonzero and preserves
the independently checked TSV for diagnosis. Every output path is published
once. Generated keys and signatures use fresh OpenSSL randomness, so the
coverage is reproducible and TSV bytes vary across runs.

The TSV fields are `label`, `expect`, `pk_hex`, `context_hex`, `msg_hex`, and
`sig_hex`.
There is no header. `slh/tests/parity.rs` reads an earlier five-field corpus,
without the context field. The empty message is an empty field. The 257-byte message
row has an authentic OpenSSL signature and expects rejection by the program's
message-length limit. Wrong context and same-size SHAKE-128s signatures are
first verified under their original parameters, then checked for rejection
under SHA2-128s with an empty context.

## Official provenance

| File | SHA-256 |
| --- | --- |
| [Pinned prompt.json](https://raw.githubusercontent.com/usnistgov/ACVP-Server/203f667c26e10a1be89dfe8da7a54498fde2d848/gen-val/json-files/SLH-DSA-sigVer-FIPS205/prompt.json) | `6465232621dbfeeb1badbc45d9e89b5f01bc825dcd2642706b0df77d5500f258` |
| [Pinned expectedResults.json](https://raw.githubusercontent.com/usnistgov/ACVP-Server/203f667c26e10a1be89dfe8da7a54498fde2d848/gen-val/json-files/SLH-DSA-sigVer-FIPS205/expectedResults.json) | `824dffe920c4e20c8270f89ff8601d2bd8654fc8ca0f0f1ffccad609c0c54092` |

Group 19 case 258 is an official rejection with a 32-byte public key, a one-byte
message, empty context, and a 7,855-byte signature. No canonical 7,856-byte
case in the published history met the interface, empty-context, and message
constraints. The group in revision
[`c719d09ba78c58c8a2083f0967c23fafb2e088bc`](https://github.com/usnistgov/ACVP-Server/tree/c719d09ba78c58c8a2083f0967c23fafb2e088bc/gen-val/json-files/SLH-DSA-sigVer-FIPS205)
has 14 cases. Its three messages of at most 256 bytes all use nonempty contexts.
Its sole empty-context message is 2,176 bytes. OpenSSL positives supply the
canonical and empty-message coverage.
