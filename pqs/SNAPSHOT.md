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
