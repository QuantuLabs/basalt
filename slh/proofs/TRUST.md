# Trust boundary

The proof uses the Lean 4.36 kernel. The declaration audit permits only `propext`, `Classical.choice`, and `Quot.sound` as logical foundations.

The identification of the Rust hash operation with the total 32-byte function in `Slh.HashModel` is an external assumption. It covers both the native implementation and the Solana SHA-256 syscall.

The connection to the Rust source relies on Charon's translation to LLBC, Aeneas's translation to Lean, and the semantics of its Rust library models. Re-extraction checks the source digests and generated definitions. Compilation to SBF and execution by the Solana runtime are outside the kernel proof.

`Slh.Spec.slhVerify` is a mathematical transcription of the pure SHA2-128s verification algorithms in FIPS 205, with a 256-byte message limit. The interpretation of the standard in that transcription is subject to review. [NIST FIPS 205](https://doi.org/10.6028/NIST.FIPS.205)

The cryptographic security of SLH-DSA, including signature unforgeability, and the security properties of SHA-256, including collision resistance, are outside the proof.
