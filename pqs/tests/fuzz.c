#include "qsign.h"
#include <stdlib.h>

/* Seeds are PK || context length || context || signature || message. */
int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    if (size < QPK_BYTES+1) return 0;
    size_t context_size = data[QPK_BYTES];
    size_t remaining = size - QPK_BYTES - 1;
    if (context_size > remaining) return 0;
    size_t signature_size = remaining - context_size;
    if (signature_size > QSIG_BYTES) signature_size = QSIG_BYTES;
    const uint8_t *context = data + QPK_BYTES + 1;
    const uint8_t *signature = context + context_size;
    const uint8_t *message = signature + signature_size;
    struct qsign_stats stats;
    qsign_verify_ctx(data, QPK_BYTES, context, context_size, message,
                     remaining - context_size - signature_size, signature, signature_size, &stats);
    if (stats.calls > 3825 || stats.bytes > 398032+context_size) abort();
    return 0;
}
