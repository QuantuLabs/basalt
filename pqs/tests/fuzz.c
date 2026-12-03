#include "qsign.h"
#include <stdlib.h>

/* Fuzz public bytes only. Seeds are PK || signature || message from the same
 * independent corpus used by the SVM benchmark. */
int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    if (size < QPK_BYTES) return 0;
    size_t signature_size = size - QPK_BYTES;
    if (signature_size > QSIG_BYTES) signature_size = QSIG_BYTES;
    const uint8_t *signature = data + QPK_BYTES;
    const uint8_t *message = signature + signature_size;
    struct qsign_stats stats;
    qsign_verify(data, QPK_BYTES, message, size - QPK_BYTES - signature_size,
                 signature, signature_size, &stats);
    if (stats.calls > 3825 || stats.bytes > 398032) abort();
    return 0;
}
