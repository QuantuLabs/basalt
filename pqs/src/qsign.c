#include "qsign.h"
#ifdef QSIGN_SBF
#define memcpy __builtin_memcpy
#define memset __builtin_memset
#else
#include <string.h>
#endif

/* FIPS 205, SHA2-128s only: n=16, h=63, d=7, h'=9, a=12, k=14, w=16.
 * Fixed-size buffers; no allocator, external crypto library or elliptic curve in core.
 * One contiguous buffer per hash syscall. Research code, NOT audited. */
enum { N=16, A=12, K=14, D=7, HP=9, WLEN=35, WOTS_HASH=0, WOTS_PK=1, TREE=2, FORS_TREE=3, FORS_ROOTS=4 };
struct ctx {
    uint8_t block[64+22+WLEN*N]; /* seed padded to 64 | ADRSc | payload */
    int failed;
#ifndef QSIGN_SBF
    struct qsign_stats *stats;
#endif
};
static void be32(uint8_t *p, uint32_t v) {
    p[0]=(uint8_t)(v>>24); p[1]=(uint8_t)(v>>16); p[2]=(uint8_t)(v>>8); p[3]=(uint8_t)v;
}
static void be64(uint8_t *p, uint64_t v) { be32(p,(uint32_t)(v>>32)); be32(p+4,(uint32_t)v); }
static uint64_t read_be(const uint8_t *p, size_t n) {
    uint64_t v=0; for(size_t i=0;i<n;i++) v=(v<<8)|p[i]; return v;
}
static inline void digest_status(struct ctx *c, uint64_t status, uint8_t out[32]) {
    if(status!=0) { c->failed=1; memset(out,0,32); }
}
#ifdef QSIGN_SBF
struct vm_slice { const uint8_t *address; uint64_t length; };
static inline void digest_slice(struct ctx *c, const struct vm_slice *slice, uint8_t out[32]) {
    typedef uint64_t (*sha256_syscall)(const uint8_t *, uint64_t, uint8_t *);
    // Static sol_sha256 ID and ABI from solana-define-syscall 5.4.0.
    const sha256_syscall sol_sha256 = (sha256_syscall)(uintptr_t)0x11f49d86u;
    digest_status(c,sol_sha256((const uint8_t *)slice,1,out),out);
}
#endif
static void digest(struct ctx *c, const uint8_t *input, size_t len, uint8_t out[32]) {
#ifdef QSIGN_SBF
    const struct vm_slice slice = {input, len};
    digest_slice(c,&slice,out);
#else
    if(c->stats) { c->stats->calls++; c->stats->bytes+=len; c->stats->half_byte_charge+=(len/2>10 ? len/2 : 10); }
    digest_status(c,qsign_sha256(input,len,out),out);
#endif
}
static void address(struct ctx *c, uint8_t layer, uint64_t tree, uint8_t type, uint32_t keypair) {
    uint8_t *a=c->block+64;
    a[0]=layer; be64(a+1,tree); a[9]=type; be32(a+10,keypair); memset(a+14,0,8);
}
static void indices(struct ctx *c, uint32_t height_or_chain, uint32_t index_or_step) {
    be32(c->block+78,height_or_chain); be32(c->block+82,index_or_step);
}
static void thash(struct ctx *c, const uint8_t *input, size_t len, uint8_t out[N]) {
    uint8_t h[32];
    if(input!=c->block+86) memcpy(c->block+86,input,len);
    digest(c,c->block,86+len,h);
    memcpy(out,h,N);
}
/* Both tree paths use the same parent hashing rule. */
static void ascend(struct ctx *c, uint8_t node[N], const uint8_t *path, uint32_t index, unsigned height) {
    uint8_t pair[2*N];
    for(unsigned j=0;j<height;j++) {
        const uint8_t *sibling=path+j*N;
        if(index&1) { memcpy(pair,sibling,N); memcpy(pair+N,node,N); }
        else { memcpy(pair,node,N); memcpy(pair+N,sibling,N); }
        index>>=1; indices(c,j+1,index); thash(c,pair,2*N,node);
    }
}
static void fors(struct ctx *c, const uint8_t *sig, const uint8_t md[21], uint64_t tree, uint32_t leaf, uint8_t out[N]) {
    uint8_t roots[K*N];
    for(unsigned i=0;i<K;i++) {
        unsigned off=i*A, value=0;
        for(unsigned j=0;j<A;j++) { unsigned bit=off+j; value=(value<<1)|((md[bit/8]>>(7-bit%8))&1u); }
        uint32_t idx=(i<<A)|value;
        address(c,0,tree,FORS_TREE,leaf); indices(c,0,idx);
        uint8_t *node=roots+i*N;
        thash(c,sig,N,node);
        ascend(c,node,sig+N,idx,A);
        sig+=(A+1)*N;
    }
    address(c,0,tree,FORS_ROOTS,leaf); thash(c,roots,sizeof(roots),out);
}
static void xmss(struct ctx *c, const uint8_t *sig, uint8_t msg[N], uint8_t layer, uint64_t tree, uint32_t leaf) {
    uint8_t lengths[WLEN], endpoints[WLEN*N];
    unsigned checksum=0;
    for(unsigned i=0;i<2*N;i++) {
        lengths[i]=(uint8_t)((msg[i/2]>>((i&1)?0:4))&15u); checksum+=15-lengths[i];
    }
    lengths[32]=(uint8_t)((checksum>>8)&15); lengths[33]=(uint8_t)((checksum>>4)&15); lengths[34]=(uint8_t)(checksum&15);
    address(c,layer,tree,WOTS_HASH,leaf);
    uint8_t *chain=c->block+86;
#ifdef QSIGN_SBF
    const struct vm_slice chain_slice = {c->block, 86+N};
    uint8_t h[32];
#endif
    for(unsigned i=0;i<WLEN;i++) {
        /* address() cleared both big-endian fields. i < 35 and j < 15. */
        c->block[81]=(uint8_t)i;
        memcpy(chain,sig+i*N,N);
        for(uint64_t j=lengths[i];j<15;j++) {
            c->block[85]=(uint8_t)j;
#ifdef QSIGN_SBF
            digest_slice(c,&chain_slice,h);
            memcpy(chain,h,N);
#else
            thash(c,chain,N,chain);
#endif
        }
        memcpy(endpoints+i*N,chain,N);
    }
    address(c,layer,tree,WOTS_PK,leaf); thash(c,endpoints,sizeof(endpoints),msg);
    address(c,layer,tree,TREE,0); ascend(c,msg,sig+WLEN*N,leaf,HP);
}
#ifdef QSIGN_SBF
int qsign_verify_sbf(const uint8_t *pk, const uint8_t *ctx, size_t ctx_len,
                     const uint8_t *msg, size_t msg_len, const uint8_t *sig) {
#else
int qsign_verify(const uint8_t *pk, size_t pk_len, const uint8_t *msg, size_t msg_len,
                 const uint8_t *sig, size_t sig_len, struct qsign_stats *stats) {
    return qsign_verify_ctx(pk,pk_len,(const uint8_t *)"",0,msg,msg_len,sig,sig_len,stats);
}
int qsign_verify_ctx(const uint8_t *pk, size_t pk_len, const uint8_t *ctx, size_t ctx_len,
                     const uint8_t *msg, size_t msg_len,
                     const uint8_t *sig, size_t sig_len, struct qsign_stats *stats) {
    if(stats) memset(stats,0,sizeof(*stats));
    if(!pk || !ctx || !msg || !sig || pk_len!=QPK_BYTES || sig_len!=QSIG_BYTES
       || ctx_len>QCTX_MAX || msg_len>QMSG_MAX) return 0;
#endif
    struct ctx c; memset(&c,0,sizeof(c)); memcpy(c.block,pk,N);
#ifndef QSIGN_SBF
    c.stats=stats;
#endif
    /* Pure SLH-DSA external interface: M' = 0x00 || len(ctx) || ctx || M. */
    uint8_t hinput[3*N+2+QCTX_MAX+QMSG_MAX], first[32], mgf[2*N+32+4], md[32];
    memcpy(hinput,sig,N); memcpy(hinput+N,pk,2*N); hinput[3*N]=0; hinput[3*N+1]=(uint8_t)ctx_len;
    memcpy(hinput+3*N+2,ctx,ctx_len); memcpy(hinput+3*N+2+ctx_len,msg,msg_len);
    digest(&c,hinput,3*N+2+ctx_len+msg_len,first);
    memcpy(mgf,sig,N); memcpy(mgf+N,pk,N); memcpy(mgf+2*N,first,32); memset(mgf+2*N+32,0,4);
    /* SHA2-128s needs m=30 bytes, so MGF1 needs only one block. */
    digest(&c,mgf,sizeof(mgf),md);
    uint64_t tree=read_be(md+21,7)&((UINT64_C(1)<<54)-1); uint32_t leaf=(uint32_t)read_be(md+28,2)&511u;
    uint8_t node[N]; const uint8_t *s=sig+N;
    fors(&c,s,md,tree,leaf,node); s+=K*(A+1)*N;
    for(unsigned layer=0;layer<D;layer++) {
        xmss(&c,s,node,(uint8_t)layer,tree,leaf); s+=(WLEN+HP)*N;
        leaf=(uint32_t)(tree&511u); tree>>=HP;
    }
    uint8_t diff=0; for(unsigned i=0;i<N;i++) diff|=node[i]^pk[N+i];
    return !c.failed && diff==0;
}
