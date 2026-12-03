#!/usr/bin/env python3
"""Differential smoke tests using ephemeral OpenSSL 3.5+ SLH-DSA keys.
No Solana CU are measured here. No private keys are retained.
"""
import ctypes as C
import pathlib, subprocess, tempfile, statistics, argparse, random, json

ROOT = pathlib.Path(__file__).resolve().parents[1]
# DER SubjectPublicKeyInfo header for id-slh-dsa-sha2-128s, 32 raw key bytes
PREFIX = bytes.fromhex('3030300b0609608648016503040314032100')
class Stats(C.Structure):
    _fields_ = [('calls', C.c_uint64), ('bytes', C.c_uint64), ('half_byte_charge', C.c_uint64)]

def read_cases(path):
    with path.open(encoding="ascii") as corpus:
        for number, line in enumerate(corpus, 1):
            fields = line.rstrip("\n").split("\t")
            if len(fields) == 5:
                fields.insert(3, "")
            if len(fields) != 6 or fields[1] not in ("valid", "invalid"):
                raise ValueError(f"{path}:{number}: invalid TSV row")
            label, expect, *blobs = fields
            yield (label, expect == "valid", *map(bytes.fromhex, blobs))


def load_verify(library):
    verify = C.CDLL(str(library.resolve())).qsign_verify_ctx
    verify.argtypes = [C.c_char_p, C.c_size_t] * 4 + [C.POINTER(Stats)]
    verify.restype = C.c_int
    return verify


def verify_case(verify, pk, context, message, signature):
    stats = Stats()
    verdict = verify(pk, len(pk), context, len(context), message, len(message),
                     signature, len(signature), C.byref(stats))
    return verdict, stats


def run(*args, **kw):
    return subprocess.run(args, check=True, **kw)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--samples", type=int, default=8)
    ap.add_argument("--corpus", nargs="+", type=pathlib.Path)
    ap.add_argument("--library", type=pathlib.Path)
    args = ap.parse_args()
    if args.corpus:
        if not args.library:
            ap.error("--corpus requires --library")
        verify = load_verify(args.library)
        accepted = rejected = 0
        for path in args.corpus:
            for label, valid, *inputs in read_cases(path):
                verdict, _ = verify_case(verify, *inputs)
                if verdict != valid:
                    raise AssertionError(f"{label}: expected {valid}, got {verdict}")
                accepted += valid
                rejected += not valid
        print(json.dumps({"valid_passed": accepted, "invalid_rejected": rejected}), flush=True)
        return
    if args.samples < 1: ap.error('samples must be positive')
    rng=random.Random(205)
    results=[]; negatives=0
    with tempfile.TemporaryDirectory() as td:
        p=pathlib.Path(td)
        run('cc','-std=c99','-O2','-Wall','-Wextra','-Werror','-fPIC','-shared',str(ROOT/'src/qsign.c'),str(ROOT/'src/host_sha.c'),'-lcrypto','-o',str(p/'libqsign.so'))
        lib=C.CDLL(str(p/'libqsign.so')); verify=lib.qsign_verify
        verify.argtypes=[C.c_char_p,C.c_size_t]*3+[C.POINTER(Stats)]; verify.restype=C.c_int
        def check(pk,m,s,expected):
            st=Stats(); got=verify(pk,len(pk),m,len(m),s,len(s),C.byref(st))
            if got != expected: raise AssertionError(f'expected {expected}, got {got}')
            return st
        for i in range(args.samples):
            run('openssl','genpkey','-algorithm','SLH-DSA-SHA2-128s','-out',str(p/'sk.pem'))
            run('openssl','pkey','-in',str(p/'sk.pem'),'-pubout','-out',str(p/'pk.pem'))
            run('openssl','pkey','-in',str(p/'sk.pem'),'-pubout','-outform','DER','-out',str(p/'pk.der'))
            der=(p/'pk.der').read_bytes(); assert der.startswith(PREFIX) and len(der)==len(PREFIX)+32
            pk=der[len(PREFIX):]; m=rng.randbytes([1,8,16,32,63,128,255,256][i%8]); (p/'msg').write_bytes(m)
            run('openssl','pkeyutl','-sign','-rawin','-inkey',str(p/'sk.pem'),'-in',str(p/'msg'),'-out',str(p/'sig'))
            run('openssl','pkeyutl','-verify','-rawin','-pubin','-inkey',str(p/'pk.pem'),'-in',str(p/'msg'),'-sigfile',str(p/'sig'),stdout=subprocess.DEVNULL)
            s=(p/'sig').read_bytes(); assert len(s)==7856
            st=check(pk,m,s,1); results.append({k:getattr(st,k) for k,_ in Stats._fields_})
            def flip(b,j): return b[:j]+bytes([b[j]^1])+b[j+1:]
            for bad_pk,bad_m,bad_s in [(flip(pk,0),m,s),(flip(pk,31),m,s),(pk,flip(m,0) if m else b'x',s),(pk,m,s[:-1]),(pk,m,s+b'\0'),(pk[:-1],m,s),(pk,b'x'*257,s)]+[(pk,m,flip(s,j)) for j in [0,16,1000,2928,7855,rng.randrange(len(s))]]:
                check(bad_pk,bad_m,bad_s,0); negatives+=1
    print(json.dumps({'openssl':subprocess.check_output(['openssl','version'],text=True).strip(),'valid_passed':len(results),'invalid_rejected':negatives,'hash_statistics':{k:{'min':min(x[k] for x in results),'mean':statistics.mean(x[k] for x in results),'max':max(x[k] for x in results)} for k in results[0]},'samples':results,'note':'Host only; half_byte_charge is an instrumentation counter, NOT measured CU or total cost.'},indent=2))
if __name__=='__main__': main()
