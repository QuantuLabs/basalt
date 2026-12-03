import Slh.Sha256

namespace Slh.Spec
abbrev Bytes := List UInt8
abbrev SHA256 := Bytes → Vector UInt8 32

def toByte := Sha256.be
def toInt := Sha256.integer
def slice (x : Bytes) (start len : Nat) := (x.drop start).take len

/-- Algorithm 4: big-endian base-2^b digits. -/
def base2b (x : Bytes) (b count : Nat) : List Nat :=
  (List.range count).map fun i => toInt x / 2^(8*x.length-b*(i+1)) % 2^b

/-- The full FIPS address fields; compression occurs only at the SHA boundary. -/
structure Address where
  layer : Nat := 0
  tree : Nat := 0
  kind : Nat := 0
  keypair : Nat := 0
  height : Nat := 0
  index : Nat := 0
  deriving Inhabited

def Address.compressed (a : Address) : Bytes :=
  toByte a.layer 1 ++ toByte a.tree 8 ++ toByte a.kind 1 ++
  toByte a.keypair 4 ++ toByte a.height 4 ++ toByte a.index 4

def Address.setTypeAndClear (a : Address) (kind : Nat) : Address :=
  { layer := a.layer, tree := a.tree, kind := kind }

/-- Section 11.2.1: F, H and T share this instantiation. -/
def tweak (sha : SHA256) (seed : Bytes) (a : Address) (m : Bytes) : Bytes :=
  (sha (seed ++ List.replicate 48 0 ++ a.compressed ++ m)).toList.take 16

/-- Algorithm 5. All callers use 0 ≤ i ≤ i+s ≤ 15. -/
def chain (sha : SHA256) (x : Bytes) (i s : Nat) (seed : Bytes) (a : Address) : Bytes :=
  (List.range s).foldl (fun node j => tweak sha seed { a with index := i+j } node) x

/-- Algorithm 8, including the three base-16 checksum digits. -/
def wotsPkFromSig (sha : SHA256) (sig m seed : Bytes) (a : Address) : Bytes := Id.run do
  let digits := base2b m 4 32
  let checksum := digits.foldl (fun s d => s+15-d) 0
  let digits := digits ++ base2b (toByte (checksum*16) 2) 4 3
  let mut nodes := []
  for i in [0:35] do
    let digit := digits[i]!
    nodes := nodes ++ chain sha (slice sig (i*16) 16) digit (15-digit) seed { a with height := i }
  return tweak sha seed { a.setTypeAndClear 1 with keypair := a.keypair } nodes

/-- Algorithm 11. SHA2-128s has h'=9 and len=35. -/
def xmssPkFromSig (sha : SHA256) (idx : Nat) (sig m seed : Bytes) (a : Address) : Bytes := Id.run do
  let wa := { a.setTypeAndClear 0 with keypair := idx }
  let mut node := wotsPkFromSig sha (sig.take 560) m seed wa
  let mut ta := { a.setTypeAndClear 2 with index := idx }
  for k in [0:9] do
    let auth := slice sig (560+k*16) 16
    let pair := if ta.index%2 == 0 then node++auth else auth++node
    ta := { ta with height := k+1, index := ta.index/2 }
    node := tweak sha seed ta pair
  return node

/-- Algorithm 13: seven XMSS layers. -/
def htVerify (sha : SHA256) (m sig seed : Bytes) (tree leaf : Nat) (root : Bytes) : Bool := Id.run do
  let mut tree := tree
  let mut leaf := leaf
  let mut node := m
  for layer in [0:7] do
    node := xmssPkFromSig sha leaf (slice sig (layer*704) 704) node seed { layer := layer, tree := tree }
    leaf := tree%512
    tree := tree/512
  return node == root

/-- Algorithm 17: fourteen height-12 FORS trees. -/
def forsPkFromSig (sha : SHA256) (sig md seed : Bytes) (a : Address) : Bytes := Id.run do
  let indices := base2b md 12 14
  let mut roots := []
  for i in [0:14] do
    let mut ta := { a with height := 0, index := i*4096+indices[i]! }
    let mut node := tweak sha seed ta (slice sig (i*208) 16)
    for j in [0:12] do
      let auth := slice sig (i*208+(j+1)*16) 16
      let pair := if ta.index%2 == 0 then node++auth else auth++node
      ta := { ta with height := j+1, index := ta.index/2 }
      node := tweak sha seed ta pair
    roots := roots++node
  return tweak sha seed { a.setTypeAndClear 4 with keypair := a.keypair } roots

/-- Section 11.2.1 and MGF1 from RFC 8017, m=30. -/
def hMsg (sha : SHA256) (r seed root m : Bytes) : Bytes :=
  let inner := (sha (r++seed++root++m)).toList
  (sha (r++seed++inner++toByte 0 4)).toList.take 30

/-- Algorithm 20. -/
def slhVerifyInternal (sha : SHA256) (m sig pk : Bytes) : Bool :=
  if sig.length != 7856 || pk.length != 32 then false else
  let seed := pk.take 16
  let root := pk.drop 16
  let digest := hMsg sha (sig.take 16) seed root m
  let tree := toInt (slice digest 21 7) % 2^54
  let leaf := toInt (slice digest 28 2) % 512
  let a : Address := { tree := tree, kind := 3, keypair := leaf }
  let fors := forsPkFromSig sha (slice sig 16 2912) (digest.take 21) seed a
  htVerify sha fors (sig.drop 2928) seed tree leaf root

/-- Algorithm 24, with the verifier ABI's 256-byte message cap. -/
def slhVerify (sha : SHA256) (pk context message signature : Bytes) : Bool :=
  if context.length > 255 || message.length > 256 then false else
  slhVerifyInternal sha ([0, UInt8.ofNat context.length]++context++message) signature pk
end Slh.Spec
