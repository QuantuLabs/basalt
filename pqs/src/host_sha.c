#include "qsign.h"
#include <openssl/sha.h>
int qsign_sha256(const uint8_t *input, size_t len, uint8_t out[32]) {
    return SHA256(input,len,out)==NULL;
}
