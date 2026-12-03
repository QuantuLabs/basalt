/* pkeyutl's oneshot buffer rejects empty input before reaching the provider. */
#include <openssl/err.h>
#include <openssl/evp.h>
#include <openssl/pem.h>
#include <stdio.h>

int main(int argc, char **argv) {
    unsigned char sig[7856], message = 0;
    size_t size = sizeof(sig);
    EVP_MD_CTX *ctx = EVP_MD_CTX_new();
    EVP_PKEY *key = NULL;
    int result = 2;

    if (ctx && argc == 1) {
        key = PEM_read_PrivateKey(stdin, NULL, NULL, NULL);
        if (key && EVP_DigestSignInit(ctx, NULL, NULL, NULL, key) == 1 &&
            EVP_DigestSign(ctx, sig, &size, &message, 0) == 1 &&
            size == sizeof(sig) && fwrite(sig, 1, size, stdout) == size)
            result = 0;
    } else if (ctx && argc == 3) {
        FILE *pub = fopen(argv[1], "rb");
        FILE *signature = fopen(argv[2], "rb");
        if (pub && signature) {
            key = d2i_PUBKEY_fp(pub, NULL);
            size = fread(sig, 1, sizeof(sig), signature);
            if (key && !ferror(signature) && fgetc(signature) == EOF &&
                EVP_DigestVerifyInit(ctx, NULL, NULL, NULL, key) == 1) {
                int verified = EVP_DigestVerify(ctx, sig, size, &message, 0);
                if (verified == 0 || verified == 1)
                    result = verified == 1 ? 0 : 1;
            }
        }
        if (pub) fclose(pub);
        if (signature) fclose(signature);
    }

    if (result == 2) ERR_print_errors_fp(stderr);
    EVP_PKEY_free(key);
    EVP_MD_CTX_free(ctx);
    return result;
}
