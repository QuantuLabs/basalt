import Basalt.CodecRoundTrip
import Basalt.WalletConsequences

open Aeneas Aeneas.Std Result WP basalt_core

namespace Basalt.Shell

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def initialData (domain key : Aeneas.Std.Array U8 32#usize) (bump : U8) : Slice U8 :=
  Slice.from (MAGIC.val ++ domain.val ++ key.val ++ List.replicate 8 0#u8 ++ [bump])
    (by scalar_tac)

theorem initialData_length (domain key : Aeneas.Std.Array U8 32#usize) (bump : U8) :
    (initialData domain key bump).length = 81 := by
  simp [initialData, Slice.length]

theorem initialized_decode (domain key : Aeneas.Std.Array U8 32#usize) (bump : U8) :
    decode (initialData domain key bump) = ok (some
      { domain := domain, key := key, nonce := 0#u64, bump := bump,
        extended := false, head := Array.repeat 32#usize 0#u8, expiry := 0#u64 }) := by
  have size := initialData_length domain key bump
  have magic : (initialData domain key bump).val.take 8 = MAGIC.val := by
    simp [initialData]
  obtain ⟨r, read⟩ := (decode_accepts_iff _).mpr ⟨Or.inl size, magic⟩
  have h := decode_spec (initialData domain key bump)
  rw [read] at h
  simp only [spec_ok] at h
  obtain ⟨d, k, ⟨bs, hb, hn⟩, b, e, p⟩ := h.2.2
  have hd : r.domain = domain := by
    apply Std.Array.ext
    simpa [initialData, List.take_append, List.drop_append] using d
  have hk : r.key = key := by
    apply Std.Array.ext
    simpa [initialData, List.take_append, List.drop_append] using k
  have hz : bs = Array.repeat 8#usize 0#u8 := by
    apply Std.Array.ext
    simpa [initialData, List.take_append, List.drop_append] using hb
  have hn0 : r.nonce = 0#u64 := by rw [hn, hz]; decide
  have hbum : r.bump = bump := by
    simpa [initialData, List.getElem?_append] using b.symm
  have z := decode_base_plan_zero _ r size read
  rw [read]
  congr 2
  cases r
  simp only [Record.mk.injEq]
  exact ⟨hd, hk, hn0, hbum, z⟩

def growData (s : Slice U8) : Slice U8 :=
  if h : s.length = 81 then
    Slice.from (s.val ++ List.replicate 40 0#u8) (by scalar_tac)
  else s

theorem growData_length (s : Slice U8) :
    (growData s).length = if s.length = 81 then 121 else s.length := by
  unfold growData
  split <;> simp_all [Slice.length]

theorem growData_identity (s : Slice U8) (i : Nat) (hi : i < 72 ∨ i = 80)
    (size : s.length = 81 ∨ s.length = 121) :
    (growData s).val[i]! = s.val[i]! := by
  unfold growData
  split
  · simp only [Slice.from_val]
    apply List.getElem!_append_left
    simp only [Slice.length] at size
    omega
  · rfl

theorem grown_decode (s : Slice U8) (before : Record)
    (size : s.length = 81) (read : decode s = ok (some before)) :
    decode (growData s) = ok (some { before with
      extended := true
      head := Array.repeat 32#usize 0#u8
      expiry := 0#u64 }) := by
  have old := decode_spec s
  rw [read] at old
  simp only [spec_ok] at old
  have len : s.val.length = 81 := size
  have gl : (growData s).length = 121 := by simp [growData_length, size]
  have gm : (growData s).val.take 8 = MAGIC.val := by
    simpa [growData, size, List.take_append, len] using old.2.1
  obtain ⟨r, hr⟩ := (decode_accepts_iff _).mpr ⟨Or.inr gl, gm⟩
  have new := decode_spec (growData s)
  rw [hr] at new
  simp only [spec_ok] at new
  obtain ⟨d, k, ⟨bs, hb, hn⟩, b, e, p⟩ := new.2.2
  obtain ⟨od, oky, ⟨obs, ohb, ohn⟩, ob, _, _⟩ := old.2.2
  have hd : r.domain = before.domain := by
    apply Std.Array.ext
    rw [d, od]
    simp [growData, size, List.drop_append, List.take_append]
  have hk : r.key = before.key := by
    apply Std.Array.ext
    rw [k, oky]
    simp [growData, size, List.drop_append, List.take_append]
  have hn0 : r.nonce = before.nonce := by
    rw [hn, ohn]
    congr 1
    apply Std.Array.ext
    rw [hb, ohb]
    simp [growData, size, List.drop_append, List.take_append]
  have hbump : r.bump = before.bump := by
    apply Option.some.inj
    rw [← b, ← ob]
    simp [growData, size]
  have he : r.extended = true := by simpa [gl] using e
  simp only [gl, ite_true] at p
  obtain ⟨ph, ex, hex, heq⟩ := p
  have hh : r.head = Array.repeat 32#usize 0#u8 := by
    apply Std.Array.ext
    simpa [growData, size, List.drop_append, List.take_append, len] using ph
  have hx : ex = Array.repeat 8#usize 0#u8 := by
    apply Std.Array.ext
    simpa [growData, size, List.drop_append, List.take_append, len] using hex
  have exp : r.expiry = 0#u64 := by rw [heq, hx]; decide
  rw [hr]
  congr 2
  cases r
  simp only [Record.mk.injEq]
  exact ⟨hd, hk, hn0, hbump, he, hh, exp⟩

def storeInput (s : Slice U8) (isAuthorize : Bool) (v : Vault) : Slice U8 :=
  if isAuthorize && v.extended then growData s else s

private theorem encoded_size (s out : Slice U8) (v : Vault)
    (encoded : encode s v = ok (true, out)) :
    s.length = (if v.extended then 121 else 81) := by
  by_contra mismatch
  have refused := (encode_refused_iff s v).mpr mismatch
  rw [encoded] at refused
  simp at refused

private theorem encoded_length (s out : Slice U8) (v : Vault)
    (encoded : encode s v = ok (true, out)) : out.length = s.length := by
  have size := encoded_size s out v encoded
  cases flag : v.extended with
  | false =>
    have len : s.length = 81 := by simpa [flag] using size
    have h := encode_base_spec s v len flag
    rw [encoded] at h
    simp only [spec_ok] at h
    simp [Slice.length, h.2, List.setSlice!, len]
  | true =>
    have len : s.length = 121 := by simpa [flag] using size
    have h := encode_plan_spec s v len flag
    rw [encoded] at h
    simp only [spec_ok] at h
    simp [Slice.length, h.2, List.setSlice!, len]

theorem storeInput_length (s : Slice U8) (isAuthorize : Bool) (v : Vault) :
    (storeInput s isAuthorize v).length =
      if isAuthorize && v.extended then
        (if s.length = 81 then 121 else s.length) else s.length := by
  unfold storeInput
  split <;> simp_all [growData_length]

theorem store_readback (s out : Slice U8) (before : Record) (v : Vault)
    (isAuthorize : Bool) (read : decode s = ok (some before))
    (encoded : encode (storeInput s isAuthorize v) v = ok (true, out))
    (base : WalletBaseInvariant v) :
    decode out = ok (some { before with
      nonce := v.nonce
      extended := v.extended
      head := v.head
      expiry := v.expiry }) ∧
    out.length = (if isAuthorize && v.extended then
      (if s.length = 81 then 121 else s.length) else s.length) := by
  have sz := encoded_size _ out v encoded
  have sameLen := encoded_length _ out v encoded
  have inv : v.extended = false →
      v.head = Array.repeat 32#usize 0#u8 ∧ v.expiry = 0#u64 := base
  have dec : decode out = ok (some { before with
      nonce := v.nonce
      extended := v.extended
      head := v.head
      expiry := v.expiry }) := by
    by_cases active : (isAuthorize && v.extended) = true
    · by_cases size : s.length = 81
      · have growRead := grown_decode s before size read
        have input : storeInput s isAuthorize v = growData s := by simp [storeInput, active]
        rw [input] at encoded sz
        obtain ⟨bytes, enc, dec⟩ := vault_roundtrip_written _ v _ growRead sz inv
        have eq : bytes = out := by
          rw [encoded] at enc
          exact (Prod.mk.inj (Result.ok_injective enc)).2.symm
        simpa [eq] using dec
      · have input : storeInput s isAuthorize v = s := by simp [storeInput, active, growData, size]
        rw [input] at encoded sz
        obtain ⟨bytes, enc, dec⟩ := vault_roundtrip_written s v before read sz inv
        have eq : bytes = out := by
          rw [encoded] at enc
          exact (Prod.mk.inj (Result.ok_injective enc)).2.symm
        exact eq ▸ dec
    · have input : storeInput s isAuthorize v = s := by simp [storeInput, active]
      rw [input] at encoded sz
      obtain ⟨bytes, enc, dec⟩ := vault_roundtrip_written s v before read sz inv
      have eq : bytes = out := by
        rw [encoded] at enc
        exact (Prod.mk.inj (Result.ok_injective enc)).2.symm
      exact eq ▸ dec
  exact ⟨dec, sameLen.trans (storeInput_length s isAuthorize v)⟩

theorem store_identity (s out : Slice U8) (before : Record) (v : Vault)
    (isAuthorize : Bool) (read : decode s = ok (some before))
    (encoded : encode (storeInput s isAuthorize v) v = ok (true, out))
    (i : Nat) (identity : i < 72 ∨ i = 80) : out.val[i]! = s.val[i]! := by
  have sz := encoded_size _ out v encoded
  have sizes := (decode_accepts_iff s).mp ⟨before, read⟩
  have keep : out.val[i]! = (storeInput s isAuthorize v).val[i]! := by
    cases flag : v.extended with
    | false =>
      apply encode_base_identity _ out v (by simpa [flag] using sz) flag encoded i identity
    | true =>
      apply encode_plan_identity _ out v (by simpa [flag] using sz) flag encoded i identity
  rw [keep]
  unfold storeInput
  split
  · exact growData_identity s i identity sizes.1
  · rfl

theorem store_resize_only_authorize (s out : Slice U8) (v : Vault)
    (isAuthorize : Bool)
    (encoded : encode (storeInput s isAuthorize v) v = ok (true, out))
    (changed : out.length ≠ s.length) :
    isAuthorize = true ∧ v.extended = true ∧ s.length = 81 ∧ out.length = 121 := by
  have h := (encoded_length _ out v encoded).trans (storeInput_length s isAuthorize v)
  cases auth : isAuthorize <;> cases ext : v.extended <;> simp [auth, ext] at h
  all_goals first
    | exact False.elim (changed h)
    | by_cases size : s.length = 81
      · simp only [size, ite_true] at h
        exact ⟨rfl, rfl, size, h⟩
      · simp only [size, ite_false] at h
        exact False.elim (changed h)

def witnessDomain : Aeneas.Std.Array U8 32#usize := Array.repeat 32#usize 11#u8
def witnessKey : Aeneas.Std.Array U8 32#usize := Array.repeat 32#usize 22#u8

def witnessRecord : Record :=
  { domain := witnessDomain, key := witnessKey, nonce := 0#u64, bump := 254#u8,
    extended := false, head := Array.repeat 32#usize 0#u8, expiry := 0#u64 }

def witnessVault : Vault :=
  { lamports := 1000#u64, nonce := 258#u64, extended := true,
    head := Array.repeat 32#usize 3#u8, expiry := 513#u64 }

theorem initialized_witness :
    decode (initialData witnessDomain witnessKey 254#u8) = ok (some witnessRecord) :=
  initialized_decode witnessDomain witnessKey 254#u8

theorem grown_witness :
    decode (growData (initialData witnessDomain witnessKey 254#u8)) =
      ok (some { witnessRecord with
        extended := true
        head := Array.repeat 32#usize 0#u8
        expiry := 0#u64 }) :=
  grown_decode _ _ (initialData_length _ _ _) initialized_witness

theorem store_witness :
    ∃ out,
      encode (storeInput (initialData witnessDomain witnessKey 254#u8) true witnessVault)
        witnessVault = ok (true, out) ∧
      decode out = ok (some { witnessRecord with
        nonce := 258#u64
        extended := true
        head := Array.repeat 32#usize 3#u8
        expiry := 513#u64 }) ∧
      out.length = 121 ∧
      (∀ i : Nat, i < 72 ∨ i = 80 →
        out.val[i]! = (initialData witnessDomain witnessKey 254#u8).val[i]!) := by
  have input : storeInput (initialData witnessDomain witnessKey 254#u8) true witnessVault =
      growData (initialData witnessDomain witnessKey 254#u8) := rfl
  have base : WalletBaseInvariant witnessVault := by
    intro h
    simp [witnessVault] at h
  obtain ⟨out, enc, _⟩ := vault_roundtrip_written _ witnessVault _ grown_witness
    (by simp [growData_length, initialData_length, witnessVault]) base
  have encoded : encode
      (storeInput (initialData witnessDomain witnessKey 254#u8) true witnessVault)
      witnessVault = ok (true, out) := by rw [input]; exact enc
  have result := store_readback _ out witnessRecord witnessVault true initialized_witness
    encoded base
  refine ⟨out, encoded, result.1, ?_, ?_⟩
  · simpa [witnessVault, initialData_length] using result.2
  · intro i hi
    exact store_identity _ out witnessRecord witnessVault true initialized_witness encoded i hi

end Basalt.Shell
