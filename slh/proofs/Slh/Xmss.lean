import Slh.Scratch
import Slh.Address
import Slh.Wots
import Slh.Ascent
import Slh.Chain
import Slh.Binding

set_option linter.concreteInstances false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open Aeneas Aeneas.Std Result ControlFlow
namespace Slh.Xmss
variable [hm : Slh.HashModel]
abbrev Block := Array U8 646#usize
abbrev Node := Array U8 16#usize
abbrev Endpoints := Array U8 560#usize


omit hm in
theorem byte_one (b : U8) : Spec.toByte b.val 1 = Slh.bytes [b] := by
  simp only [Spec.toByte, Sha256.be, List.range_one, List.map_cons, List.map_nil,
    Nat.sub_self, Nat.zero_sub, Nat.pow_zero, Nat.div_one, Slh.bytes]
  congr 1
  apply UInt8.toNat_inj.mp
  change b.val % 256 % 256 = b.val
  have hb : b.val < 256 := b.hmax
  simp only [Nat.mod_eq_of_lt hb]

omit hm in
/-- Exact compression framing: the SHA call consumes all 560 endpoint bytes. -/
theorem compression_input (block : Block) (endpoints : Endpoints)
    (layer : U8) (tree : U64) (leaf : U32) :
    (do let b ← basalt_slh.address block layer tree 1#u8 leaf
        Slh.Scratch.fillEndpoints b endpoints) ⦃ r =>
      Slh.bytes r.val = Slh.bytes (block.val.take 64) ++
        (Spec.Address.mk layer.val tree.val 1 leaf.val 0 0).compressed ++
        Slh.bytes endpoints.val ⦄ := by
  step with Slh.Framing.address_spec block layer 1#u8 tree leaf as ⟨b,hb⟩
  apply WP.spec_mono (Slh.Scratch.fillEndpoints_content b endpoints)
  intro r hr
  change b.val = Slh.Scratch.addressData block.val layer tree 1#u8 leaf at hb
  rw [hr,hb,Slh.Scratch.addressData_view _ _ _ _ _ (by scalar_tac)]
  have ba (xs ys : List U8) : Slh.bytes (xs++ys) = Slh.bytes xs ++ Slh.bytes ys := List.map_append
  have hz : Slh.bytes (List.replicate 8 0#u8) = Spec.toByte 0 4 ++ Spec.toByte 0 4 := by rfl
  simp only [ba,Slh.Address.u32,Slh.Address.u64,hz,Spec.Address.compressed,
    byte_one,show (1#u8).val = 1 from rfl,List.append_assoc]
  rfl

/-- Actual final-stage computation, before any semantic claim about ascent. -/
theorem finish_actual (block : Block) (sig : Slice U8)
    (layer : U8) (tree : U64) (leaf : U32)
    (hlen : 704 ≤ sig.val.length) :
    Slh.Scratch.xmssFinish block sig layer tree leaf ⦃ r =>
      ∃ (node : Node) (b : Block) (path : Slice U8),
        Slh.bytes node.val = (hm.sha256 (Slh.bytes block.val)).toList.take 16 ∧
        b.val = Slh.Scratch.addressData block.val layer tree 2#u8 0#u32 ∧
        path.val = (sig.val.drop 560).take 144 ∧
        basalt_slh.ascend b node path leaf 9#usize = .ok r ⦄ := by
  unfold Slh.Scratch.xmssFinish
  step as ⟨input,hinput⟩
  step with Slh.Framing.sha256_spec as ⟨d,hd⟩
  step with Slh.Framing.truncate_spec as ⟨node,hn⟩
  step with Slh.Framing.address_spec as ⟨b,hb⟩
  step as ⟨path,hp⟩
  obtain ⟨r,he,_⟩ := Slh.Scratch.result_of_spec (Slh.Paths.ascend_total b node path leaf 9#usize (by simp_all [List.slice]) (by decide))
  simp only [he,WP.spec_ok]
  refine ⟨node,b,path,?_,hb,?_,he⟩
  · rw [hn]
    rw [show Slh.bytes (d.val.take 16) = (Slh.bytes d.val).take 16 from List.map_take]
    simpa [Array.to_slice,hinput] using congrArg (List.take 16) hd
  · simpa [List.slice] using hp

omit hm in
def wotsDigits (m : Spec.Bytes) : List Nat :=
  let ds := Spec.base2b m 4 32
  ds ++ Spec.base2b (Spec.toByte ((ds.foldl (fun s d => s+15-d) 0)*16) 2) 4 3

omit hm in
def endpoint (sha : Spec.SHA256) (sig m seed : Spec.Bytes) (a : Spec.Address)
    (i : Nat) : Spec.Bytes :=
  let d := (wotsDigits m)[i]!
  Spec.chain sha (Spec.slice sig (i*16) 16) d (15-d) seed {a with height := i}

omit hm in
theorem range_fold {α β : Type} (n : Nat) (f : α → Nat → α) (initial : α) (finish : α → β) :
    (Id.run do
      let mut state := initial
      for i in [0:n] do state := f state i
      return finish state) = finish ((List.range n).foldl f initial) := by
  simp [Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,
    List.range_eq_range',Std.Legacy.Range.size]

omit hm in
theorem wotsPkFromSig_fold (sha : Spec.SHA256) (sig m seed : Spec.Bytes) (a : Spec.Address) :
    Spec.wotsPkFromSig sha sig m seed a =
      Spec.tweak sha seed {a.setTypeAndClear 1 with keypair := a.keypair}
        ((List.range 35).foldl (fun nodes i => nodes ++ endpoint sha sig m seed a i) []) := by
  simpa only [Spec.wotsPkFromSig,endpoint,wotsDigits] using
    (range_fold 35 (fun nodes i => nodes ++ endpoint sha sig m seed a i) []
      (Spec.tweak sha seed {a.setTypeAndClear 1 with keypair := a.keypair}))

omit hm in
def authenticationStep (sha : Spec.SHA256) (sig seed : Spec.Bytes)
    (state : Spec.Bytes × Spec.Address) (k : Nat) : Spec.Bytes × Spec.Address :=
  let auth := Spec.slice sig (560+k*16) 16
  let pair := if state.2.index%2 == 0 then state.1++auth else auth++state.1
  let a := { state.2 with height := k+1, index := state.2.index/2 }
  (Spec.tweak sha seed a pair,a)

omit hm in
theorem xmssPkFromSig_fold (sha : Spec.SHA256) (idx : Nat)
    (sig m seed : Spec.Bytes) (a : Spec.Address) :
    Spec.xmssPkFromSig sha idx sig m seed a =
      ((List.range 9).foldl (authenticationStep sha sig seed)
        (Spec.wotsPkFromSig sha (sig.take 560) m seed {a.setTypeAndClear 0 with keypair := idx},
         {a.setTypeAndClear 2 with index := idx})).1 := by
  unfold Spec.xmssPkFromSig
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

omit hm in
/-- Every constructor records one actual endpoint call and its exact transfer. -/
inductive EndpointTrace (sig : Slice U8) (lengths : Array U8 35#usize) :
    Usize → Block → Endpoints → Block → Endpoints → Prop
  | done (i b es) (hi : ¬ i.val < 35) : EndpointTrace sig lengths i b es b es
  | next (i b es pre s b' es' j out final)
      (hi : i.val < 35)
      (hp : pre.val = Slh.Scratch.wotsInput b.val sig i)
      (hs : s.val = (lengths.val[i.val]!).val)
      (hc : basalt_slh.chain pre s = .ok b')
      (he : es'.val = es.val.setSlice! (i.val*16) ((b'.val.drop 86).take 16))
      (hj : j.val = i.val+1)
      (tail : EndpointTrace sig lengths j b' es' out final) :
      EndpointTrace sig lengths i b es out final

theorem endpoint_iteration_actual (sig : Slice U8) (lengths : Array U8 35#usize)
    (block : Block) (endpoints : Endpoints) (i : Usize)
    (hlen : 560 ≤ sig.val.length) :
    ∃ b es, basalt_slh.xmss_pk_loop block sig lengths endpoints i = .ok (b,es) ∧
      EndpointTrace sig lengths i block endpoints b es := by
  suffices ∀ n (b : Block) (es : Endpoints) (j : Usize), 35-j.val = n →
      ∃ out final, basalt_slh.xmss_pk_loop b sig lengths es j = .ok (out,final) ∧
        EndpointTrace sig lengths j b es out final by
    exact this _ block endpoints i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro b es j hn
    obtain ⟨r,hr,hbody⟩ := Slh.Scratch.result_of_spec
      (Slh.Scratch.xmss_body_content sig lengths b es j hlen)
    by_cases hj : j.val < 35
    · simp only [hj,ite_true] at hbody
      obtain ⟨pre,s,b',es',j',hp,hs,hc,he,hj',rfl⟩ := hbody
      obtain ⟨out,final,ho,ht⟩ := ih (35-j'.val) (by omega) b' es' j' rfl
      refine ⟨out,final,?_,EndpointTrace.next j b es pre s b' es' j' out final hj hp hs hc he hj' ht⟩
      rw [Slh.Scratch.xmss_loop_unroll,hr,Aeneas.Std.bind_ok]
      exact ho
    · simp only [hj,ite_false] at hbody
      subst r
      refine ⟨b,es,?_,EndpointTrace.done j b es hj⟩
      rw [Slh.Scratch.xmss_loop_unroll,hr,Aeneas.Std.bind_ok]

omit hm in
private theorem authentication_address (source packed : Block) (layer : U8) (tree : U64) (leaf : U32)
    (hp : packed.val.take 73 = (Slh.Scratch.addressData source.val layer tree 1#u8 leaf).take 73) :
    Slh.Scratch.reuseAddress packed 2#u8 74#usize = basalt_slh.address packed layer tree 2#u8 0#u32 := by
  have hs : source.val.length = 646 := by scalar_tac
  have hb : packed.val.length = 646 := by scalar_tac
  have h64 : packed.val.take 64 = source.val.take 64 := by
    have h := congrArg (List.take 64) hp
    simp only [List.take_take, show min 64 73 = 64 from rfl, Slh.Scratch.addressData] at h
    simp (disch := omega) only [Slh.Scratch.take_setSlice_before, Slh.Scratch.take_set_before] at h
    exact h
  have h73 : packed.val.take 73 = (source.val.take 64 ++ [layer]) ++ (core.num.U64.to_be_bytes tree).val := by
    rw [hp, Slh.Scratch.addressData]
    rw [Slh.Scratch.take_setSlice_before _ _ _ _ (by decide),
      Slh.Scratch.take_setSlice_before _ _ _ _ (by decide), Slh.Scratch.take_set_before _ _ _ _ (by decide)]
    rw [Slh.Scratch.take_setSlice_to _ _ 65 73 (by scalar_tac) (by simp [hs]),
      show (65 : Nat) = 64+1 from rfl, Slh.Scratch.take_set_end _ _ _ (by simp [hs])]
  apply Slh.Scratch.reuseAddress_eq_address_of_prefix packed layer 2#u8 tree 0#u32 74#usize (by decide)
  change (Slh.Scratch.addressData packed.val layer tree 2#u8 0#u32).take 86 =
    (packed.val.set 73 2#u8).take (73+1) ++ List.replicate 12 0#u8
  rw [Slh.Scratch.addressData_view _ _ _ _ _ hb, Slh.Scratch.take_set_end _ _ _ (by omega), h73, h64]
  have hz : (core.num.U32.to_be_bytes 0#u32).val = [0#u8, 0#u8, 0#u8, 0#u8] := by
    apply Slh.Binding.bytes_injective
    rw [Slh.Address.u32]
    rfl
  simp only [List.append_assoc, hz]
  rfl

theorem xmss_factor (block : Block) (sig : Slice U8) (message : Node)
    (layer : U8) (tree : U64) (leaf : U32) :
    basalt_slh.xmss_pk block sig message layer tree leaf = (do
      let lengths ← basalt_slh.wots_lengths message
      let initial ← basalt_slh.address block layer tree 0#u8 leaf
      let (b,es) ← basalt_slh.xmss_pk_loop initial sig lengths
        (Array.repeat 560#usize 0#u8) 0#usize
      let packed ← do
        let b' ← Slh.Scratch.reuseAddress b 1#u8 78#usize
        Slh.Scratch.fillEndpoints b' es
      Slh.Scratch.xmssFinishReuse packed sig leaf) := by
  unfold basalt_slh.xmss_pk Slh.Scratch.fillEndpoints Slh.Scratch.xmssFinishReuse Slh.Scratch.reuseAddress
  simp only [Bind.bind, Aeneas.Std.bind_assoc,Slh.Scratch.bind_pair,Aeneas.Std.bind_ok,
    Aeneas.Std.uncurry_apply_pair]

/-- A complete actual computation boundary: digits, all endpoints, compression, ascent. -/
theorem xmss_actual (block : Block) (sig : Slice U8) (message : Node)
    (layer : U8) (tree : U64) (leaf : U32) (hlen : 704 ≤ sig.val.length) :
    ∃ (lengths : Array U8 35#usize) (initial b packed : Block) (es : Endpoints),
      lengths.val.map (fun x => x.val) = wotsDigits (Slh.bytes message.val) ∧
      initial.val = Slh.Scratch.addressData block.val layer tree 0#u8 leaf ∧
      EndpointTrace sig lengths 0#usize initial (Array.repeat 560#usize 0#u8) b es ∧
      Slh.bytes packed.val = Slh.bytes (b.val.take 64) ++
        (Spec.Address.mk layer.val tree.val 1 leaf.val 0 0).compressed ++ Slh.bytes es.val ∧
      basalt_slh.xmss_pk block sig message layer tree leaf =
        Slh.Scratch.xmssFinish packed sig layer tree leaf := by
  obtain ⟨lengths,hl,hd⟩ := Slh.Scratch.result_of_spec (Slh.Wots.wots_lengths_base2b message)
  obtain ⟨initial,hi,hiv⟩ := Slh.Scratch.result_of_spec
    (Slh.Framing.address_spec block layer 0#u8 tree leaf)
  obtain ⟨b,es,hloop,htrace⟩ := endpoint_iteration_actual sig lengths initial
    (Array.repeat 560#usize 0#u8) 0#usize (by omega)
  obtain ⟨packed,hp,hpv⟩ := Slh.Scratch.result_of_spec (compression_input b es layer tree leaf)
  have pref := Slh.Scratch.xmss_loop_prefix_to initial sig lengths (Array.repeat 560#usize 0#u8)
    0#usize (by omega) 78 (by omega)
  simp only [hloop, WP.spec_ok] at pref
  change initial.val = Slh.Scratch.addressData block.val layer tree 0#u8 leaf at hiv
  have r1 := Slh.Scratch.reuseAddress_after_prefix78 block b layer 0#u8 1#u8 tree leaf (pref.trans (congrArg (List.take 78) hiv))
  obtain ⟨tagged, ha, hav⟩ := Slh.Scratch.result_of_spec (Slh.Framing.address_spec b layer 1#u8 tree leaf)
  change tagged.val = Slh.Scratch.addressData b.val layer tree 1#u8 leaf at hav
  have filled : Slh.Scratch.fillEndpoints tagged es = .ok packed := by simpa only [ha, Aeneas.Std.bind_ok] using hp
  have data := Slh.Scratch.fillEndpoints_content tagged es
  simp only [filled, WP.spec_ok] at data
  have ht : tagged.val.length = 646 := by scalar_tac
  have hp73 : packed.val.take 73 = (Slh.Scratch.addressData b.val layer tree 1#u8 leaf).take 73 := by
    rw [data, List.take_append, List.take_take]
    simp only [List.length_take, ht]
    change tagged.val.take 73 ++ es.val.take 0 = _
    simp only [List.take_zero, List.append_nil, hav]
  have r2 := authentication_address b packed layer tree leaf hp73
  have fin : Slh.Scratch.xmssFinishReuse packed sig leaf = Slh.Scratch.xmssFinish packed sig layer tree leaf := by
    unfold Slh.Scratch.xmssFinishReuse Slh.Scratch.xmssFinish
    rw [r2]
  refine ⟨lengths,initial,b,packed,es,hd,hiv,htrace,hpv,?_⟩
  rw [xmss_factor,hl,Aeneas.Std.bind_ok,hi,Aeneas.Std.bind_ok,hloop,
    Aeneas.Std.bind_ok,Aeneas.Std.uncurry_apply_pair,r1,hp,Aeneas.Std.bind_ok,fin]

omit hm in
theorem address_auth_prefix (block : Block) (layer : U8) (tree : U64)
    (seed : Spec.Bytes)
    (hp : Slh.bytes (block.val.take 64) = seed ++ List.replicate 48 0) :
    basalt_slh.address block layer tree 2#u8 0#u32 ⦃ r =>
      Slh.bytes (r.val.take 81) = seed ++ List.replicate 48 0 ++
        Spec.toByte layer.val 1 ++ Spec.toByte tree.val 8 ++ Spec.toByte 2 1 ++
        Spec.toByte 0 4 ++ [0,0,0] ⦄ := by
  apply WP.spec_mono (Slh.Framing.address_spec block layer 2#u8 tree 0#u32)
  intro r hr
  change r.val = Slh.Scratch.addressData block.val layer tree 2#u8 0#u32 at hr
  have hv := Slh.Scratch.addressData_view block.val layer tree 2#u8 0#u32 (by scalar_tac)
  have ht := congrArg (fun xs => Slh.bytes (xs.take 81)) hv
  have h64 : (block.val.take 64).length = 64 := by
    have hb : block.val.length = 646 := by scalar_tac
    simp [hb]
  have h8 : (core.num.U64.to_be_bytes tree).val.length = 8 := by scalar_tac
  have h4 : (core.num.U32.to_be_bytes 0#u32).val.length = 4 := by scalar_tac
  simp only [List.take_take,show min 81 86 = 81 from rfl] at ht
  rw [hr]
  rw [ht]
  simp only [List.take_append,List.length_append,List.length_singleton,h64,h8,h4,
    List.take_of_length_le (by omega : (block.val.take 64).length ≤ 81),
    List.take_of_length_le (by omega : (core.num.U64.to_be_bytes tree).val.length ≤ 16),
    List.take_of_length_le (by omega : (core.num.U32.to_be_bytes 0#u32).val.length ≤ 7)]
  have ba (xs ys : List U8) : Slh.bytes (xs++ys) = Slh.bytes xs ++ Slh.bytes ys := List.map_append
  simp only [ba,hp,Slh.Address.u64,Slh.Address.u32,byte_one,List.append_assoc]
  rfl

/-- FIPS authentication over the nine actual siblings after exact WOTS compression. -/
theorem finish_fips (block : Block) (sig : Slice U8) (seed endpoints : Spec.Bytes)
    (layer : U8) (tree : U64) (leaf : U32) (hlen : 704 ≤ sig.val.length)
    (hp : Slh.bytes (block.val.take 64) = seed ++ List.replicate 48 0)
    (hf : Slh.bytes block.val = seed ++ List.replicate 48 0 ++
      (Spec.Address.mk layer.val tree.val 1 leaf.val 0 0).compressed ++ endpoints) :
    Slh.Scratch.xmssFinish block sig layer tree leaf ⦃ r =>
      Slh.bytes r.1.val = Slh.Ascent.authSpecFold hm.sha256 seed
        (Spec.Address.mk layer.val tree.val 2 0 0 0)
        (Spec.slice (Slh.bytes sig.val) 560 144) 9 0
        (Spec.tweak hm.sha256 seed (Spec.Address.mk layer.val tree.val 1 leaf.val 0 0) endpoints)
        leaf.val ⦄ := by
  unfold Slh.Scratch.xmssFinish
  step as ⟨input,hinput⟩
  step with Slh.Framing.sha256_spec as ⟨d,hd⟩
  step with Slh.Framing.truncate_spec as ⟨node,hn⟩
  step with address_auth_prefix block layer tree seed hp as ⟨b,hb⟩
  step as ⟨path,hpath⟩
  have hn' : Slh.bytes node.val = Spec.tweak hm.sha256 seed
      (Spec.Address.mk layer.val tree.val 1 leaf.val 0 0) endpoints := by
    rw [hn]
    rw [show Slh.bytes (d.val.take 16) = (Slh.bytes d.val).take 16 from List.map_take]
    rw [hd]
    simpa [Array.to_slice,hinput,Spec.tweak] using congrArg (fun xs => (hm.sha256 xs).toList.take 16) hf
  apply WP.spec_mono (Slh.Ascent.ascend_fips b node path leaf 9#usize seed
    (Spec.Address.mk layer.val tree.val 2 0 0 0) (by simp_all [List.slice]) (by decide) hb)
  intro r hr
  rw [hn'] at hr
  simpa [hpath,Spec.slice,Slh.bytes,List.slice,List.map_take,List.map_drop] using hr

omit hm in
theorem sibling_slice (sig : Spec.Bytes) (k : Nat) (hk : k < 9) :
    Spec.slice (Spec.slice sig 560 144) (k*16) 16 =
      Spec.slice sig (560+k*16) 16 := by
  simp only [Spec.slice,List.drop_take,List.drop_drop,List.take_take]
  rw [Nat.min_eq_left (by omega : 16 ≤ 144-k*16)]

omit hm in
theorem authentication_fold_fips (sha : Spec.SHA256) (sig seed : Spec.Bytes)
    (a : Spec.Address) (count j : Nat) (node : Spec.Bytes) (ix height : Nat)
    (hj : j+count ≤ 9) :
    ((List.range' j count).foldl (authenticationStep sha sig seed)
      (node,{a with height := height,index := ix})).1 =
    Slh.Ascent.authSpecFold sha seed a (Spec.slice sig 560 144) count j node ix := by
  induction count generalizing j node ix height with
  | zero => rfl
  | succ count ih =>
    rw [List.range'_succ,List.foldl_cons]
    simp only [authenticationStep]
    rw [ih (j+1) _ (ix/2) (j+1) (by omega)]
    rw [Slh.Ascent.authSpecFold]
    congr 1
    simp [Slh.Ascent.authStep,sibling_slice sig j (by omega)]

omit hm in
theorem xmssPkFromSig_authFold (sha : Spec.SHA256) (idx : Nat)
    (sig m seed : Spec.Bytes) (a : Spec.Address) :
    Spec.xmssPkFromSig sha idx sig m seed a =
      Slh.Ascent.authSpecFold sha seed (a.setTypeAndClear 2) (Spec.slice sig 560 144) 9 0
        (Spec.wotsPkFromSig sha (sig.take 560) m seed {a.setTypeAndClear 0 with keypair := idx}) idx := by
  rw [xmssPkFromSig_fold,List.range_eq_range']
  exact authentication_fold_fips sha sig seed (a.setTypeAndClear 2) 9 0 _ idx 0 (by decide)

theorem EndpointTrace.prefix (sig : Slice U8) (lengths : Array U8 35#usize)
    (i : Usize) (b out : Block) (es final : Endpoints)
    (h : EndpointTrace sig lengths i b es out final) (k : Nat) (hk : k ≤ 81) :
    out.val.take k = b.val.take k := by
  induction h with
  | done => rfl
  | next i b es pre s b' es' j out final hi hp hs hc he hj tail ih =>
    have hchain : b'.val.take k = pre.val.take k := by
      have h := Slh.Scratch.chain_prefix pre s k (by omega)
      simpa only [hc,WP.spec_ok] using h
    rw [ih,hchain,hp,Slh.Scratch.wotsInput]
    rw [Slh.Scratch.take_setSlice_before _ _ _ _ (by omega),
      Slh.Scratch.take_set_before _ _ _ _ hk]

/-- Actual XMSS reaches FIPS authentication of the 35 actually computed endpoints. -/
theorem xmss_final_fips (block : Block) (sig : Slice U8) (message : Node)
    (seed : Spec.Bytes) (layer : U8) (tree : U64) (leaf : U32)
    (hlen : 704 ≤ sig.val.length)
    (hp : Slh.bytes (block.val.take 64) = seed ++ List.replicate 48 0) :
    basalt_slh.xmss_pk block sig message layer tree leaf ⦃ r =>
      ∃ (lengths : Array U8 35#usize) (initial b : Block) (es : Endpoints),
        lengths.val.map (fun x => x.val) = wotsDigits (Slh.bytes message.val) ∧
        initial.val = Slh.Scratch.addressData block.val layer tree 0#u8 leaf ∧
        EndpointTrace sig lengths 0#usize initial (Array.repeat 560#usize 0#u8) b es ∧
        Slh.bytes r.1.val = Slh.Ascent.authSpecFold hm.sha256 seed
          (Spec.Address.mk layer.val tree.val 2 0 0 0)
          (Spec.slice (Slh.bytes sig.val) 560 144) 9 0
          (Spec.tweak hm.sha256 seed (Spec.Address.mk layer.val tree.val 1 leaf.val 0 0)
            (Slh.bytes es.val)) leaf.val ⦄ := by
  obtain ⟨lengths,initial,b,packed,es,hd,hi,ht,hpacked,he⟩ :=
    xmss_actual block sig message layer tree leaf hlen
  have hinit : initial.val.take 64 = block.val.take 64 := by
    rw [hi,Slh.Scratch.addressData]
    simp (disch := omega) only [Slh.Scratch.take_setSlice_before,Slh.Scratch.take_set_before]
  have hb : b.val.take 64 = block.val.take 64 :=
    (EndpointTrace.prefix sig lengths _ _ _ _ _ ht 64 (by omega)).trans hinit
  have h64 : (Slh.bytes (b.val.take 64)).length = 64 := by
    have hl : b.val.length = 646 := by scalar_tac
    simp [Slh.bytes,hl]
  have hp' : Slh.bytes (packed.val.take 64) = seed ++ List.replicate 48 0 := by
    rw [show Slh.bytes (packed.val.take 64) = (Slh.bytes packed.val).take 64 from List.map_take,
      hpacked,List.append_assoc,List.take_left' h64,hb,hp]
  have hf : Slh.bytes packed.val = seed ++ List.replicate 48 0 ++
      (Spec.Address.mk layer.val tree.val 1 leaf.val 0 0).compressed ++ Slh.bytes es.val := by
    simpa only [hb,hp] using hpacked
  rw [he]
  apply WP.spec_mono (finish_fips packed sig seed (Slh.bytes es.val) layer tree leaf hlen hp' hf)
  intro r hr
  exact ⟨lengths,initial,b,es,hd,hi,ht,hr⟩

omit hm in
theorem chainPrefix_set_height (seed : Spec.Bytes) (a : Spec.Address) (old h : Nat)
    (hs : seed.length = 16) (ho : old < 256) (hh : h < 256) :
    (Slh.Chain.chainPrefix seed {a with height := old}).set 81 (UInt8.ofNat h) =
      Slh.Chain.chainPrefix seed {a with height := h} := by
  simp only [Slh.Chain.chainPrefix,Slh.Chain.addressStem,
    Slh.Chain.counter_bytes old ho,Slh.Chain.counter_bytes h hh]
  simp [List.set_append,hs,Spec.toByte,Sha256.be,List.length_append]

/-- One actual chain call, including an arbitrary previous counter byte. -/
theorem endpoint_chain_fips (pre b out : Block) (sig : Slice U8) (i s : Usize)
    (seed : Spec.Bytes) (a : Spec.Address) (old : Nat)
    (hs : seed.length = 16) (hi : i.val < 35) (ho : old < 256)
    (hlen : 560 ≤ sig.val.length) (hd : s.val ≤ 15)
    (hb : Slh.bytes (b.val.take 85) = Slh.Chain.chainPrefix seed {a with height := old})
    (hp : pre.val = Slh.Scratch.wotsInput b.val sig i)
    (hc : basalt_slh.chain pre s = .ok out) :
    Slh.bytes ((out.val.drop 86).take 16) =
      Spec.chain hm.sha256 (Spec.slice (Slh.bytes sig.val) (i.val*16) 16)
        s.val (15-s.val) seed {a with height := i.val} ∧
    Slh.bytes (out.val.take 85) = Slh.Chain.chainPrefix seed {a with height := i.val} := by
  have hpre : Slh.bytes (pre.val.take 85) =
      Slh.Chain.chainPrefix seed {a with height := i.val} := by
    rw [hp,Slh.Scratch.wotsInput,Slh.Scratch.take_setSlice_before _ _ _ _ (by omega)]
    simp only [List.take_set,Slh.bytes,List.map_set] at *
    rw [hb,Slh.Chain.cast_byte,chainPrefix_set_height seed a old i.val hs ho (by omega)]
  have hlen16 : ((sig.val.drop (i.val*16)).take 16).length = 16 := by
    simp only [List.length_take,List.length_drop]
    omega
  have hnode : (Spec.slice (Slh.bytes sig.val) (i.val*16) 16).length = 16 := by
    simpa [Spec.slice,Slh.bytes,List.map_take,List.map_drop] using hlen16
  have hprelen : pre.val.length = 646 := by scalar_tac
  have hview : Slh.bytes (pre.val.take 102) =
      Slh.Chain.chainPrefix seed {a with height := i.val} ++
        [UInt8.ofBitVec pre.val[85].bv] ++
        Spec.slice (Slh.bytes sig.val) (i.val*16) 16 := by
    have hv : pre.val.take 102 = pre.val.take 86 ++ ((sig.val.drop (i.val*16)).take 16) := by
      rw [hp,Slh.Scratch.wotsInput]
      rw [← show 86+((sig.val.drop (i.val*16)).take 16).length = 102 by omega,
        Slh.Scratch.take_setSlice_exact _ _ _ (by simp [hlen16])]
      rw [Slh.Scratch.take_setSlice_before _ _ _ _ (by omega)]
    rw [hv,show (86 : Nat) = 85+1 from rfl,List.take_succ_eq_append_getElem (by omega)]
    simpa only [Slh.bytes,List.map_append,List.map_cons,List.map_nil,
      Spec.slice,List.map_take,List.map_drop,List.append_assoc] using
      congrArg (fun xs => xs ++ [UInt8.ofBitVec pre.val[85].bv] ++
        Spec.slice (Slh.bytes sig.val) (i.val*16) 16) hpre
  have hchain := Slh.Chain.chain_spec pre s seed
    (Spec.slice (Slh.bytes sig.val) (i.val*16) 16) {a with height := i.val}
    (UInt8.ofBitVec pre.val[85].bv) hs hnode hd hview
  have hprefix := Slh.Scratch.chain_prefix pre s 85 (by omega)
  constructor
  · simpa only [hc,WP.spec_ok] using hchain
  · have hh : out.val.take 85 = pre.val.take 85 := by simpa only [hc,WP.spec_ok] using hprefix
    rw [hh]
    exact hpre

omit hm in
theorem wotsDigits_bound (m : Spec.Bytes) (d : Nat) (hd : d ∈ wotsDigits m) : d ≤ 15 := by
  simp only [wotsDigits,List.mem_append,Spec.base2b] at hd
  rcases hd with hd | hd
  all_goals
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hd
    omega

theorem EndpointTrace.fips (sig : Slice U8) (lengths : Array U8 35#usize)
    (i : Usize) (b out : Block) (es final : Endpoints)
    (h : EndpointTrace sig lengths i b es out final)
    (seed m : Spec.Bytes) (a : Spec.Address) (old : Nat)
    (hs : seed.length = 16) (hlen : 560 ≤ sig.val.length)
    (hd : lengths.val.map (fun x => x.val) = wotsDigits m)
    (hiBound : i.val ≤ 35) (ho : old < 256)
    (hb : Slh.bytes (b.val.take 85) = Slh.Chain.chainPrefix seed {a with height := old}) :
    Slh.bytes final.val = Slh.bytes (es.val.take (i.val*16)) ++
      (List.range' i.val (35-i.val)).flatMap (endpoint hm.sha256 (Slh.bytes sig.val) m seed a) := by
  induction h generalizing old with
  | done i b es hi =>
    have heq : i.val = 35 := by omega
    have hl : es.val.length = 560 := by scalar_tac
    simp [heq,Slh.bytes,hl]
  | next i b es pre s b' es' j out final hi hp hs' hc he hj tail ih =>
    have himem : s.val ∈ wotsDigits m := by
      rw [← hd,hs',getElem!_pos lengths.val i.val (by scalar_tac)]
      exact List.mem_map.mpr ⟨_,List.getElem_mem _,rfl⟩
    have hdigit : s.val = (wotsDigits m)[i.val]! := by
      have H := congrArg (fun xs : List Nat => xs[i.val]!) hd
      have hdl : (wotsDigits m).length = 35 := by simp [wotsDigits,Spec.base2b]
      simpa only [getElem!_pos (lengths.val.map (fun x => x.val)) i.val (by simp; scalar_tac),
        getElem!_pos (wotsDigits m) i.val (by omega),getElem!_pos lengths.val i.val (by scalar_tac),List.getElem_map,hs'] using H
    obtain ⟨hnode,hprefix⟩ := endpoint_chain_fips pre b b' sig i s seed a old hs hi ho hlen
      (wotsDigits_bound m s.val himem) hb hp hc
    have hend : Slh.bytes ((b'.val.drop 86).take 16) =
        endpoint hm.sha256 (Slh.bytes sig.val) m seed a i.val := by
      simpa only [endpoint,hdigit] using hnode
    have hnode16 : ((b'.val.drop 86).take 16).length = 16 := by
      have hb' : b'.val.length = 646 := by scalar_tac
      simp [hb']
    have hpre : Slh.bytes (es'.val.take (j.val*16)) =
        Slh.bytes (es.val.take (i.val*16)) ++ endpoint hm.sha256 (Slh.bytes sig.val) m seed a i.val := by
      rw [he,hj,show (i.val+1)*16 = i.val*16+((b'.val.drop 86).take 16).length by omega,
        Slh.Scratch.take_setSlice_exact _ _ _ (by
          have he : es.val.length = 560 := by scalar_tac
          omega)]
      simpa only [Slh.bytes,List.map_append] using congrArg
        (fun xs => Slh.bytes (es.val.take (i.val*16)) ++ xs) hend
    rw [ih i.val (by omega) (by omega) hprefix,hpre]
    rw [show 35-i.val = (35-(i.val+1))+1 by omega,List.range'_succ,List.flatMap_cons,hj]
    simp only [List.append_assoc]

omit hm in
theorem addressData_chain_prefix (block : Block) (layer : U8) (tree : U64) (leaf : U32)
    (seed : Spec.Bytes)
    (hp : Slh.bytes (block.val.take 64) = seed ++ List.replicate 48 0) :
    Slh.bytes ((Slh.Scratch.addressData block.val layer tree 0#u8 leaf).take 85) =
      Slh.Chain.chainPrefix seed (Spec.Address.mk layer.val tree.val 0 leaf.val 0 0) := by
  have hv := Slh.Scratch.addressData_view block.val layer tree 0#u8 leaf (by scalar_tac)
  have ht := congrArg (fun xs => Slh.bytes (xs.take 85)) hv
  have h64 : (block.val.take 64).length = 64 := by
    have hb : block.val.length = 646 := by scalar_tac
    simp [hb]
  have h8 : (core.num.U64.to_be_bytes tree).val.length = 8 := by scalar_tac
  have h4 : (core.num.U32.to_be_bytes leaf).val.length = 4 := by scalar_tac
  simp only [List.take_take,show min 85 86 = 85 from rfl] at ht
  rw [ht]
  simp only [List.take_append,List.length_append,List.length_singleton,h64,h8,h4,
    List.take_of_length_le (by omega : (block.val.take 64).length ≤ 85),
    List.take_of_length_le (by omega : (core.num.U64.to_be_bytes tree).val.length ≤ 20),
    List.take_of_length_le (by omega : (core.num.U32.to_be_bytes leaf).val.length ≤ 11)]
  have ba (xs ys : List U8) : Slh.bytes (xs++ys) = Slh.bytes xs ++ Slh.bytes ys := List.map_append
  simp only [ba,hp,Slh.Address.u64,Slh.Address.u32,byte_one,
    Slh.Chain.chainPrefix,Slh.Chain.addressStem,List.append_assoc]
  rfl

omit hm in
theorem endpoint_take (sha : Spec.SHA256) (sig m seed : Spec.Bytes) (a : Spec.Address)
    (i : Nat) (hi : i < 35) :
    endpoint sha (sig.take 560) m seed a i = endpoint sha sig m seed a i := by
  unfold endpoint
  simp only [Spec.slice,List.drop_take,List.take_take]
  rw [Nat.min_eq_left (by omega : 16 ≤ 560-i*16)]

/-- Extracted XMSS reconstruction implements FIPS 205 Algorithm 11. -/
theorem xmss_pk_spec (block : Block) (sig : Slice U8) (message : Node)
    (seed : Spec.Bytes) (layer : U8) (tree : U64) (leaf : U32)
    (hs : seed.length = 16) (hlen : 704 ≤ sig.val.length)
    (hp : Slh.bytes (block.val.take 64) = seed ++ List.replicate 48 0) :
    basalt_slh.xmss_pk block sig message layer tree leaf ⦃ r =>
      Slh.bytes r.1.val = Spec.xmssPkFromSig hm.sha256 leaf.val (Slh.bytes sig.val)
        (Slh.bytes message.val) seed (Spec.Address.mk layer.val tree.val 0 0 0 0) ⦄ := by
  apply WP.spec_mono (xmss_final_fips block sig message seed layer tree leaf hlen hp)
  rintro r ⟨lengths,initial,b,es,hd,hi,ht,hr⟩
  let a := Spec.Address.mk layer.val tree.val 0 leaf.val 0 0
  have hinit : Slh.bytes (initial.val.take 85) = Slh.Chain.chainPrefix seed {a with height := 0} := by
    rw [hi]
    exact addressData_chain_prefix block layer tree leaf seed hp
  have hes := EndpointTrace.fips sig lengths 0#usize initial b
    (Array.repeat 560#usize 0#u8) es ht seed (Slh.bytes message.val) a 0 hs
    (by omega) hd (by decide) (by decide) hinit
  simp only [show (0#usize).val = 0 from rfl,Nat.zero_mul,List.take_zero,
    Slh.bytes,List.map_nil,List.nil_append,Nat.sub_zero] at hes
  have hwots : Spec.wotsPkFromSig hm.sha256 ((Slh.bytes sig.val).take 560)
      (Slh.bytes message.val) seed a =
      Spec.tweak hm.sha256 seed (Spec.Address.mk layer.val tree.val 1 leaf.val 0 0) (Slh.bytes es.val) := by
    rw [wotsPkFromSig_fold,← List.flatMap_eq_foldl]
    change Spec.tweak hm.sha256 seed (Spec.Address.mk layer.val tree.val 1 leaf.val 0 0) _ = _
    congr 1
    rw [show Slh.bytes es.val = (List.range 35).flatMap
      (endpoint hm.sha256 (Slh.bytes sig.val) (Slh.bytes message.val) seed a) from by
        simpa only [List.range_eq_range',Slh.bytes] using hes]
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i hi
    exact endpoint_take _ _ _ _ _ i (List.mem_range.mp hi)
  rw [xmssPkFromSig_authFold]
  rw [← hwots] at hr
  exact hr

theorem xmss_pk_eq_spec (block : Block) (sig : Slice U8) (message : Node)
    (seed : Spec.Bytes) (layer : U8) (tree : U64) (leaf : U32)
    (hs : seed.length = 16) (hlen : sig.val.length = 704)
    (hp : Slh.bytes (block.val.take 64) = seed ++ List.replicate 48 0) :
    ∃ node scratch, basalt_slh.xmss_pk block sig message layer tree leaf = .ok (node,scratch) ∧
      Slh.bytes node.val = Spec.xmssPkFromSig hm.sha256 leaf.val (Slh.bytes sig.val)
        (Slh.bytes message.val) seed (Spec.Address.mk layer.val tree.val 0 0 0 0) := by
  obtain ⟨⟨node,scratch⟩,he,hv⟩ := Slh.Scratch.result_of_spec
    (xmss_pk_spec block sig message seed layer tree leaf hs (by omega) hp)
  exact ⟨node,scratch,he,hv⟩

end Slh.Xmss
