# PQS verifier snapshot

Sources copied from the verified local PQS revision `1b73605`. This is a
separately built program. The expected SBPF v3 test ELF is 8,800 bytes with
SHA-256 `7e3bee90082dce24afea83555681441d0f6e69623c2c8740279bd673f88647f8`.

On the pinned LiteSVM corpus, the verifier accepted 128 fresh OpenSSL
signatures and one published BoringSSL signature. It rejected 17 invalid
inputs and a separate malformed opcode probe. The median was 365,790 CU for
the signed legacy verifier transaction with its signature already staged.

The wallet binds this program's local fixture address in its withdrawal
intent. A public deployment requires the deployment address and executable
to be pinned through an independently reviewed release.
