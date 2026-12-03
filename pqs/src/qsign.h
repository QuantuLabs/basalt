#ifndef QSIGN_H
#define QSIGN_H
#include <stddef.h>
#include <stdint.h>
#define QSIG_BYTES 7856u
#define QPK_BYTES 32u
#define QMSG_MAX 256u
#define QCTX_MAX 255u
/* Research-only verifier. Pure FIPS 205 SLH-DSA-SHA2-128s with a context string.
 * Does not authorize accounts or move funds. Hash backend is supplied separately. */
#ifdef QSIGN_SBF
/* The SBF entrypoint validates every size before calling this fixed-size ABI. */
int qsign_verify_sbf(const uint8_t *pk, const uint8_t *ctx, size_t ctx_len,
                     const uint8_t *msg, size_t msg_len, const uint8_t *sig);
#else
int qsign_sha256(const uint8_t *input, size_t len, uint8_t out[32]);
struct qsign_stats { uint64_t calls, bytes, half_byte_charge; };
int qsign_verify_ctx(const uint8_t *pk, size_t pk_len, const uint8_t *ctx, size_t ctx_len,
                     const uint8_t *msg, size_t msg_len,
                     const uint8_t *sig, size_t sig_len, struct qsign_stats *stats);
/* Empty context. */
int qsign_verify(const uint8_t *pk, size_t pk_len, const uint8_t *msg, size_t msg_len,
                 const uint8_t *sig, size_t sig_len, struct qsign_stats *stats);
#endif
#endif
