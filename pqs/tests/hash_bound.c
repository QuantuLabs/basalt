#include "qsign.h"
#include <assert.h>
#include <string.h>

/* Deliberately artificial hashes force zero at every WOTS+ layer. The first
 * backend failure must remain fatal even though the reconstructed root matches. */
int qsign_sha256(const uint8_t *input, size_t len, uint8_t out[32]) {
    static int first = 1;
    (void)input;
    (void)len;
    memset(out, 0, 32);
    int failed = first;
    first = 0;
    return failed;
}

int main(void) {
    static const uint8_t pk[QPK_BYTES], msg[QMSG_MAX], signature[QSIG_BYTES];
    struct qsign_stats stats;
    assert(!qsign_verify(pk, sizeof(pk), msg, sizeof(msg), signature, sizeof(signature), &stats));
    assert(stats.calls == 3825 && stats.bytes == 398032);
}
