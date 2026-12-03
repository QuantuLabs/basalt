# Published SLH-DSA-SHA2-128s positive

BoringSSL's EVP corpus publishes a successful `VerifyMessage` case for pure
SLH-DSA-SHA2-128s with the default empty context. The 11-byte message is
`Hello world`. The 32-byte public key is the example from RFC 9909 Appendix
C.1. The 7,856-byte message signature is published by BoringSSL. [BoringSSL case](https://github.com/google/boringssl/blob/5aa397a5b69b2762ce3fa1084a9caf75fece3936/crypto/evp/test/slhdsa_tests.txt#L64-L67) · [RFC 9909 public key](https://www.rfc-editor.org/rfc/rfc9909.html#appendix-C.1)

- BoringSSL source SHA-256 `f7d5c6d229021ff17089bc87be21a25bedc57006af8cadc7eb392d3295627648`
- Raw signature SHA-256 `193e0e7f111a57223b91d7cd92a348c000026470e89ada3768df1c4674558e2c`

OpenSSL 3.6.4 independently accepted the published signature with external
message encoding and the default empty context. The C host verifier also
accepted it. The `openssl-ref-` prefix records the OpenSSL check and the row
label identifies BoringSSL as the source.

From the repository root, pipe the pinned source into the extractor so any
upstream signing key material stays in memory. Supply the path to an OpenSSL
3.5+ executable with `--openssl` if needed.

```sh
commit=5aa397a5b69b2762ce3fa1084a9caf75fece3936
url="https://raw.githubusercontent.com/google/boringssl/$commit/crypto/evp/test/slhdsa_tests.txt"
mkdir -p .work/official-vectors
curl -fsSI --connect-timeout 3 --max-time 5 "$url" &&
  curl -fsS --connect-timeout 3 --max-time 10 "$url" |
    python3 -B tests/official_positive.py > .work/official-vectors/boringssl-positive.tsv
```

The output is one headerless row in existing corpus order
(`label`, `expect`, `pk_hex`, `msg_hex`, `sig_hex`).
