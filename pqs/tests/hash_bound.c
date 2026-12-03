#include "qsign.h"
#include <assert.h>
#include <string.h>

static int fail_next;

/* Deliberately artificial hashes force zero at every WOTS+ layer. */
int qsign_sha256(const uint8_t *input, size_t len, uint8_t out[32]) {
    (void)input;
    (void)len;
    memset(out, 0, 32);
    int failed = fail_next;
    fail_next = 0;
    return failed;
}

int main(void) {
    static const uint8_t pk[QPK_BYTES], msg[QMSG_MAX], signature[QSIG_BYTES];
    static const uint8_t context[QCTX_MAX+1];
    struct qsign_stats stats;
    /* A backend failure is fatal even if the reconstructed root matches. */
    fail_next = 1;
    assert(!qsign_verify(pk, sizeof(pk), msg, sizeof(msg), signature, sizeof(signature), &stats));
    assert(stats.calls == 3825 && stats.bytes == 398032 && stats.half_byte_charge == 199016);
    assert(qsign_verify_ctx(pk, sizeof(pk), context, QCTX_MAX, msg, sizeof(msg),
                            signature, sizeof(signature), &stats));
    assert(stats.calls == 3825 && stats.bytes == 398287 && stats.half_byte_charge == 199143);
    assert(!qsign_verify_ctx(pk, sizeof(pk), context, sizeof(context), msg, sizeof(msg),
                             signature, sizeof(signature), &stats));
    assert(!stats.calls && !stats.bytes && !stats.half_byte_charge);
}
