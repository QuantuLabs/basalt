import Std

namespace Slh
namespace Sha256

def be (x n : Nat) : List UInt8 := (List.range n).map fun i => UInt8.ofNat (x / 256^(n-1-i) % 256)
def integer (xs : List UInt8) : Nat := xs.foldl (fun a b => a*256+b.toNat) 0
private def rotr (x : UInt32) (n : UInt32) := (x >>> n) ||| (x <<< (32-n))
private def constants : Array UInt32 := #[
0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2]
private def compress (state : Array UInt32) (block : List UInt8) : Array UInt32 := Id.run do
  let mut w := ((List.range 16).map fun i => UInt32.ofNat (integer ((block.drop (4*i)).take 4))).toArray
  for i in [16:64] do
    let x := w[i-15]!
    let y := w[i-2]!
    w := w.push (w[i-16]! + (rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)) + w[i-7]! + (rotr y 17 ^^^ rotr y 19 ^^^ (y >>> 10)))
  let mut a := state[0]!
  let mut b := state[1]!
  let mut c := state[2]!
  let mut d := state[3]!
  let mut e := state[4]!
  let mut f := state[5]!
  let mut g := state[6]!
  let mut h := state[7]!
  for i in [0:64] do
    let t1 := h + (rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25) + ((e &&& f) ^^^ ((~~~e) &&& g)) + constants[i]! + w[i]!
    let t2 := (rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))
    h := g
    g := f
    f := e
    e := d+t1
    d := c
    c := b
    b := a
    a := t1+t2
  return (#[a,b,c,d,e,f,g,h]).mapIdx fun i x => x+state[i]!

/-- Pure SHA-256, with output length enforced by its type. -/
def hash (input : List UInt8) : Vector UInt8 32 := Id.run do
  let padded := input ++ [128] ++ List.replicate ((119-input.length%64)%64) 0 ++ be (input.length*8) 8
  let mut state : Array UInt32 := #[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]
  for i in [0:padded.length/64] do
    state := compress state ((padded.drop (64*i)).take 64)
  return Vector.ofFn fun i => UInt8.ofNat (state[i.val/4]!.toNat / 256^(3-i.val%4) % 256)

/-- SHA-256 of the empty byte string. -/
theorem hash_empty :
    (hash []).toList =
      [0xe3, 0xb0, 0xc4, 0x42, 0x98, 0xfc, 0x1c, 0x14,
       0x9a, 0xfb, 0xf4, 0xc8, 0x99, 0x6f, 0xb9, 0x24,
       0x27, 0xae, 0x41, 0xe4, 0x64, 0x9b, 0x93, 0x4c,
       0xa4, 0x95, 0x99, 0x1b, 0x78, 0x52, 0xb8, 0x55] := by
  decide +kernel

/-- SHA-256 of the three ASCII bytes of abc. -/
theorem hash_abc :
    (hash "abc".toUTF8.data.toList).toList =
      [0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea,
       0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
       0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c,
       0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad] := by
  decide +kernel

/-- SHA-256 of the 56-byte example whose padding extends into a second block. -/
theorem hash_two_block_example :
    (hash
      "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8.data.toList).toList =
      [0x24, 0x8d, 0x6a, 0x61, 0xd2, 0x06, 0x38, 0xb8,
       0xe5, 0xc0, 0x26, 0x93, 0x0c, 0x3e, 0x60, 0x39,
       0xa3, 0x3c, 0xe4, 0x59, 0x64, 0xff, 0x21, 0x67,
       0xf6, 0xec, 0xed, 0xd4, 0x19, 0xdb, 0x06, 0xc1] := by
  decide +kernel

end Sha256
end Slh
