import Slh.Spec

private def nibble (c : Char) : Except String Nat :=
  if '0' ≤ c && c ≤ '9' then .ok (c.toNat-'0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then .ok (c.toNat-'a'.toNat+10)
  else if 'A' ≤ c && c ≤ 'F' then .ok (c.toNat-'A'.toNat+10)
  else .error "non-hex character"

private def decodePairs : List Char → Except String (List UInt8)
  | [] => .ok []
  | a::b::rest => do
    let x ← nibble a
    let y ← nibble b
    return UInt8.ofNat (16*x+y) :: (← decodePairs rest)
  | [_] => .error "odd hex length"

private def hex (s : String) : IO (List UInt8) :=
  match decodePairs s.toList with
  | .ok xs => pure xs
  | .error e => throw (IO.userError e)

private def ensure (b : Bool) (message : String) : IO Unit :=
  unless b do throw (IO.userError message)

private def kat (input expected : String) : IO Unit := do
  let want ← hex expected
  ensure ((Slh.Sha256.hash input.toUTF8.data.toList).toList == want) "SHA-256 known answer mismatch"

/-- Compiled, strict full-corpus checker. Any malformed row or mismatch fails. -/
def main (args : List String) : IO Unit := do
  let path ← match args with
    | [p] => pure p
    | _ => throw (IO.userError "usage: slh_vectors extended.tsv")
  kat "" "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
  kat "abc" "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
  kat "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq" "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
  let content ← IO.FS.readFile path
  let mut lines := content.splitOn "\n"
  if lines.getLast! == "" then lines := lines.dropLast
  let mut positives := 0
  let mut negatives := 0
  let mut contextual := false
  let mut labels : List String := []
  for line in lines do
    match line.splitOn "\t" with
    | [name, status, p, m, s] =>
      ensure (!name.isEmpty && !labels.contains name) "empty or duplicate label"
      labels := name::labels
      let expected ← match status with
        | "valid" => pure true
        | "invalid" => pure false
        | _ => throw (IO.userError "unknown validity label")
      let pk ← hex p
      let msg ← hex m
      let sig ← hex s
      let actual := Slh.Spec.slhVerify Slh.Sha256.hash pk [] msg sig
      ensure (actual == expected) s!"verification mismatch: {name}"
      if expected then positives := positives+1 else negatives := negatives+1
      if name == "openssl-invalid-wrong-context" then
        ensure (Slh.Spec.slhVerify Slh.Sha256.hash pk "corpus".toUTF8.data.toList msg sig) "positive corpus context rejected"
        ensure (!(Slh.Spec.slhVerify Slh.Sha256.hash pk "wrong".toUTF8.data.toList msg sig)) "wrong context accepted"
        contextual := true
    | _ => throw (IO.userError "expected exactly five TSV columns")
  ensure (positives == 129 && negatives == 17 && contextual) "corpus counts/context control missing"
  IO.println s!"PASS SHA-256 KATs=3; corpus valid={positives} invalid={negatives}; corpus context positive and wrong-context negative"
