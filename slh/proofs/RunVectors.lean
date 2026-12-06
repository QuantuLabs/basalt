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

/-- Checks every labeled public key, context, message and signature against its expected verdict. -/
def main (args : List String) : IO Unit := do
  let path ← match args with
    | [p] => pure p
    | _ => throw (IO.userError "usage: slh_vectors corpus.tsv")
  let content ← IO.FS.readFile path
  let mut lines := content.splitOn "\n"
  if lines.getLast! == "" then lines := lines.dropLast
  ensure (!lines.isEmpty) "empty corpus"
  let mut positives := 0
  let mut negatives := 0
  let mut labels : List String := []
  for line in lines do
    match line.splitOn "\t" with
    | [name, status, pkHex, ctxHex, msgHex, sigHex] =>
      ensure (!name.isEmpty && !labels.contains name) "empty or duplicate label"
      labels := name::labels
      let expected ← match status with
        | "valid" => pure true
        | "invalid" => pure false
        | _ => throw (IO.userError "unknown validity label")
      let pk ← hex pkHex
      let ctx ← hex ctxHex
      let msg ← hex msgHex
      let sig ← hex sigHex
      let actual := Slh.Spec.slhVerify Slh.Sha256.hash pk ctx msg sig
      ensure (actual == expected) s!"verification mismatch: {name}"
      if expected then positives := positives+1 else negatives := negatives+1
    | _ => throw (IO.userError "expected exactly six TSV columns")
  IO.println s!"PASS corpus valid={positives} invalid={negatives}"
