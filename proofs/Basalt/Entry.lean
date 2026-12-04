/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import BasaltCore
public import BasaltSlh.Funs

/-! # Production instruction dispatch

Translation of `program/src/entry.rs` at source 17235294f2dd.
The runtime supplies account and invocation operations.
The loader prelude is in `program/src/adapter.rs`.
-/
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

namespace basalt
set_option autoImplicit false

/-- [solana_program_error::ProgramError]
    Source: 'solana-program-error-3.0.1/src/lib.rs', lines 57:0-57:21
    Name pattern: [solana_program_error::ProgramError]
    Visibility: public -/
@[discriminant isize, rust_type "solana_program_error::ProgramError"]
inductive solana_program_error.ProgramError where
| Custom : Std.U32 → solana_program_error.ProgramError
| InvalidArgument : solana_program_error.ProgramError
| InvalidInstructionData : solana_program_error.ProgramError
| InvalidAccountData : solana_program_error.ProgramError
| AccountDataTooSmall : solana_program_error.ProgramError
| InsufficientFunds : solana_program_error.ProgramError
| IncorrectProgramId : solana_program_error.ProgramError
| MissingRequiredSignature : solana_program_error.ProgramError
| AccountAlreadyInitialized : solana_program_error.ProgramError
| UninitializedAccount : solana_program_error.ProgramError
| NotEnoughAccountKeys : solana_program_error.ProgramError
| AccountBorrowFailed : solana_program_error.ProgramError
| MaxSeedLengthExceeded : solana_program_error.ProgramError
| InvalidSeeds : solana_program_error.ProgramError
| BorshIoError : solana_program_error.ProgramError
| AccountNotRentExempt : solana_program_error.ProgramError
| UnsupportedSysvar : solana_program_error.ProgramError
| IllegalOwner : solana_program_error.ProgramError
| MaxAccountsDataAllocationsExceeded : solana_program_error.ProgramError
| InvalidRealloc : solana_program_error.ProgramError
| MaxInstructionTraceLengthExceeded : solana_program_error.ProgramError
| BuiltinProgramsMustConsumeComputeUnits : solana_program_error.ProgramError
| InvalidAccountOwner : solana_program_error.ProgramError
| ArithmeticOverflow : solana_program_error.ProgramError
| Immutable : solana_program_error.ProgramError
| IncorrectAuthority : solana_program_error.ProgramError

/-- Trait declaration: [basalt::entry::HashParts]
    Source: 'src/entry.rs', lines 18:0-20:1 -/
structure entry.HashParts (Self : Type _) where
  put : Self → Std.Usize → Slice Std.U8 → Result Self

/-- Trait declaration: [basalt::entry::Runtime]
    Source: 'src/entry.rs', lines 28:0-90:1 -/
structure entry.Runtime (Self : Type _) (Self_Account : Type _) (Self_Call :
  Type _) (Self_Rent : Type _) (Self_ReadGuard : Type _) (Self_WriteGuard :
  Type _) where
  program_id : Self → Result (Array Std.U8 32#usize)
  address : Self → Self_Account → Result (Array Std.U8 32#usize)
  writable : Self → Self_Account → Result Bool
  executable : Self → Self_Account → Result Bool
  owned : Self → Self_Account → Result Bool
  data_len : Self → Self_Account → Result Std.Usize
  lamports : Self → Self_Account → Result Std.U64
  set_lamports : Self → Self_Account → Std.U64 → Result Self
  borrow : Self → Self_Account → Result ((core.result.Result Self_ReadGuard
    solana_program_error.ProgramError) × Self)
  bytes : Self_ReadGuard → Result (Slice Std.U8)
  release : Self → Self_ReadGuard → Result Self
  borrow_mut : Self → Self_Account → Result ((core.result.Result
    Self_WriteGuard solana_program_error.ProgramError) × Self)
  bytes_mut : Self_WriteGuard → Result ((Slice Std.U8) × (Slice Std.U8 →
    Self_WriteGuard))
  release_mut : Self → Self_WriteGuard → Result Self
  clock : Self → Result (core.result.Result Std.U64
    solana_program_error.ProgramError)
  rent : Self → Result (core.result.Result Self_Rent
    solana_program_error.ProgramError)
  minimum : Self → Self_Rent → Std.Usize → Result (core.result.Result
    Std.U64 solana_program_error.ProgramError)
  derive : Self → Slice (Slice Std.U8) → Result (Option (Array Std.U8
    32#usize))
  hash : Self → Slice (Slice Std.U8) → Result (Array Std.U8 32#usize)
  binding : Self → Slice Std.U8 → Slice Std.U8 → Result (Option (Array
    Std.U8 32#usize))
  proves : Slice Std.U8 → Array Std.U8 32#usize → Array Std.U8 32#usize →
    Result Bool
  call_accounts : Self_Account → Result Self_Call
  put_meta : Self_Call → Std.Usize → Self_Account → Bool → Bool →
    Result Self_Call
  invoke : Self → Self_Account → Self_Call → Std.Usize → Slice Std.U8
    → Array (Slice Std.U8) 4#usize → Result ((core.result.Result Unit
    solana_program_error.ProgramError) × Self)
  signer : Self → Self_Account → Result Bool
  system_id : Self → Result (Array Std.U8 32#usize)
  system_owned : Self → Self_Account → Result Bool
  find : Self → Slice (Slice Std.U8) → Result (Option ((Array Std.U8
    32#usize) × Std.U8))
  resize : Self → Self_Account → Std.Usize → Result ((core.result.Result
    Unit solana_program_error.ProgramError) × Self)
  transfer : Self → Self_Account → Self_Account → Std.U64 → Result
    ((core.result.Result Unit solana_program_error.ProgramError) × Self)
  allocate : Self → Self_Account → Std.U64 → Array (Slice Std.U8) 4#usize
    → Result ((core.result.Result Unit solana_program_error.ProgramError) ×
    Self)
  assign : Self → Self_Account → Array (Slice Std.U8) 4#usize → Result
    ((core.result.Result Unit solana_program_error.ProgramError) × Self)
  close_account : Self → Self_Account → Result ((core.result.Result Unit
    solana_program_error.ProgramError) × Self)
  receipt_start : Slice Std.U8 → Array Std.U8 32#usize → Slice Std.U8 →
    Slice Std.U8 → Slice Std.U8 → Result ((core.result.Result Unit
    solana_program_error.ProgramError) × (Slice Std.U8))
  receipt_step : Slice Std.U8 → Slice Std.U8 → Result ((core.result.Result
    Unit solana_program_error.ProgramError) × (Slice Std.U8))

set_option linter.unusedVariables false in
/-- [basalt::entry::array::{closure}]
    Source: 'src/entry.rs', lines 426:17-426:57 -/
@[reducible]
def entry.array.closure (N : Std.Usize) := Unit

/-- [basalt::entry::Loaded]
    Source: 'src/entry.rs', lines 154:0-159:1 -/
structure entry.Loaded where
  vault : basalt_core.Vault
  domain : Array Std.U8 32#usize
  key : Array Std.U8 32#usize
  bump : Array Std.U8 1#usize

open core.result.Result.Insts.CoreOpsTry_traitFromResidualResult
open core.slice.index
open solana_program_error.ProgramError

/-- Trait implementation: [core::array::equality::{impl core::cmp::PartialEq<[U; N]> for [T; N]}]
    Source: '/rustc/library/core/src/array/equality.rs', lines 5:0-7:28
    Name pattern: [core::cmp::PartialEq<[@T; @N], [@U; @N]>] -/
@[reducible, rust_trait_impl "core::cmp::PartialEq<[@T; @N], [@U; @N]>"]
def Array.Insts.CoreCmpPartialEqArray {T : Type _} {U : Type _} (N : Std.Usize)
  (cmpPartialEqInst : core.cmp.PartialEq T U) : core.cmp.PartialEq (Array T N)
  (Array U N) := {
  eq := core.array.equality.PartialEqArray.eq cmpPartialEqInst
  ne := core.array.equality.PartialEqArray.ne cmpPartialEqInst
}

/-- Trait implementation: [core::clone::impls::{impl core::clone::Clone for &'_0 T}]
    Source: '/rustc/library/core/src/clone.rs', lines 780:4-780:44
    Name pattern: [core::clone::Clone<&'0 @T>] -/
@[reducible, rust_trait_impl "core::clone::Clone<&'0 @T>"]
def Shared0T.Insts.CoreCloneClone (T : Type _) : core.clone.Clone T := {
  clone := core.clone.impls.CloneShared.clone
}

/-- [basalt::entry::MAX_ACCOUNTS]
    Source: 'src/entry.rs', lines 12:0-12:60 -/
@[global_simps, irreducible]
def entry.MAX_ACCOUNTS : Result Std.Usize :=
  3#usize + basalt_core.MAX_CPI_ACCOUNTS

/-- [basalt::entry::SEED]
    Source: 'src/entry.rs', lines 13:0-13:38 -/
@[global_simps, irreducible]
def entry.SEED : Slice Std.U8 :=
  Array.to_slice
    (Array.make 14#usize [
      113#u8, 117#u8, 97#u8, 110#u8, 116#u8, 117#u8, 45#u8, 107#u8, 101#u8,
      101#u8, 112#u8, 45#u8, 118#u8, 49#u8
      ])

/-- [basalt::entry::INVALID_SIGNATURE]
    Source: 'src/entry.rs', lines 14:0-14:33 -/
@[global_simps, irreducible] def entry.INVALID_SIGNATURE : Std.U32 := 1#u32

/-- [basalt::entry::{impl basalt::entry::HashParts<'p> for [&'p [u8]; 124usize]}::put]:
    Source: 'src/entry.rs', lines 23:4-25:5 -/
def ArraySharedPSliceU8124.Insts.BasaltEntryHashParts.put
  (self : Array (Slice Std.U8) 124#usize) (index : Std.Usize)
  (bytes : Slice Std.U8) :
  Result (Array (Slice Std.U8) 124#usize)
  := do
  Array.update self index bytes

/-- Trait implementation: [basalt::entry::{impl basalt::entry::HashParts<'p> for [&'p [u8];
    124usize]}]
    Source: 'src/entry.rs', lines 22:0-26:1 -/
@[reducible]
def ArraySharedPSliceU8124.Insts.BasaltEntryHashParts : entry.HashParts (Array
  (Slice Std.U8) 124#usize) := {
  put := ArraySharedPSliceU8124.Insts.BasaltEntryHashParts.put
}

/-- [basalt::entry::account_count]:
    Source: 'src/entry.rs', lines 93:0-99:1 -/
def entry.account_count
  (count : Std.Usize) :
  Result (core.result.Result Unit solana_program_error.ProgramError)
  := do
  if count = 0#usize
  then
    ok (core.result.Result.Err
      solana_program_error.ProgramError.InvalidArgument)
  else
    let i ← entry.MAX_ACCOUNTS
    if count > i
    then
      ok (core.result.Result.Err
        solana_program_error.ProgramError.InvalidArgument)
    else ok (core.result.Result.Ok ())

/-- [basalt::entry::read_accounts]: loop body 0:
    Source: 'src/entry.rs', lines 103:4-110:1 -/
@[rust_loop_body]
def entry.read_accounts_loop.body
  {T0 : Type _} (coreopsfunctionFnMutT0TupleUsizeResultBoolProgramErrorInst :
  core.ops.function.FnMut T0 Std.Usize (core.result.Result Bool
  solana_program_error.ProgramError)) (count : Std.Usize) (next : T0)
  (i : Std.Usize) :
  Result (ControlFlow (T0 × Std.Usize) ((core.result.Result Unit
    solana_program_error.ProgramError) × T0))
  := do
  if i < count
  then
    let (r, next1) ←
      coreopsfunctionFnMutT0TupleUsizeResultBoolProgramErrorInst.call_mut next
        i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      if val
      then let i1 ← i + 1#usize
           ok (cont (next1, i1))
      else
        ok (done (core.result.Result.Err
          solana_program_error.ProgramError.InvalidArgument, next1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame solana_program_error.ProgramError)
          residual
      ok (done (r1, next1))
  else ok (done (core.result.Result.Ok (), next))

/-- [basalt::entry::read_accounts]: loop 0:
    Source: 'src/entry.rs', lines 103:4-110:1 -/
@[rust_loop]
def entry.read_accounts_loop
  {T0 : Type _} (coreopsfunctionFnMutT0TupleUsizeResultBoolProgramErrorInst :
  core.ops.function.FnMut T0 Std.Usize (core.result.Result Bool
  solana_program_error.ProgramError)) (count : Std.Usize) (next : T0)
  (i : Std.Usize) :
  Result ((core.result.Result Unit solana_program_error.ProgramError) × T0)
  := do
  loop
    (fun (next1, i1) => entry.read_accounts_loop.body
      coreopsfunctionFnMutT0TupleUsizeResultBoolProgramErrorInst count next1
      i1)
    (next, i)

/-- [basalt::entry::read_accounts]:
    Source: 'src/entry.rs', lines 101:0-110:1 -/
@[reducible]
def entry.read_accounts
  {T0 : Type _} (coreopsfunctionFnMutT0TupleUsizeResultBoolProgramErrorInst :
  core.ops.function.FnMut T0 Std.Usize (core.result.Result Bool
  solana_program_error.ProgramError)) (count : Std.Usize) (next : T0) :
  Result ((core.result.Result Unit solana_program_error.ProgramError) × T0)
  := do
  entry.read_accounts_loop
    coreopsfunctionFnMutT0TupleUsizeResultBoolProgramErrorInst count next
    0#usize

/-- [basalt::entry::sponsored]:
    Source: 'src/entry.rs', lines 572:0-592:1 -/
def entry.sponsored
  {H : Type _} {Clause0_Account : Type _} {Clause0_Call : Type _} {Clause0_Rent
  : Type _} {Clause0_ReadGuard : Type _} {Clause0_WriteGuard : Type _}
  (RuntimeInst : entry.Runtime H Clause0_Account Clause0_Call Clause0_Rent
  Clause0_ReadGuard Clause0_WriteGuard) (h : H) (sponsor : Clause0_Account)
  (receipt : Clause0_Account) (seed : Array Std.U8 16#usize) :
  Result ((core.result.Result Unit solana_program_error.ProgramError) × H)
  := do
  let b ← RuntimeInst.signer h sponsor
  if b
  then
    let b1 ← RuntimeInst.writable h receipt
    if b1
    then
      let b2 ← RuntimeInst.owned h receipt
      if b2
      then
        let i ← RuntimeInst.data_len h receipt
        if i != basalt_slh.receipt.RECEIPT_LEN
        then
          ok (core.result.Result.Err
            solana_program_error.ProgramError.InvalidAccountData, h)
        else
          let b3 ← RuntimeInst.executable h receipt
          if b3
          then
            ok (core.result.Result.Err
              solana_program_error.ProgramError.InvalidAccountData, h)
          else
            let a ← RuntimeInst.address h sponsor
            let s ← lift (Array.to_slice a)
            let s1 ← lift (Array.to_slice seed)
            let a1 ← RuntimeInst.program_id h
            let s2 ← lift (Array.to_slice a1)
            let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
            let derived ← RuntimeInst.hash h s3
            let a2 ← RuntimeInst.address h receipt
            let b4 ←
              core.cmp.impls.PartialEqShared.ne
                (Array.Insts.CoreCmpPartialEqArray 32#usize
                core.cmp.PartialEqU8) a2 derived
            if b4
            then
              ok (core.result.Result.Err
                solana_program_error.ProgramError.InvalidSeeds, h)
            else ok (core.result.Result.Ok (), h)
      else
        ok (core.result.Result.Err
          solana_program_error.ProgramError.InvalidAccountData, h)
    else
      ok (core.result.Result.Err
        solana_program_error.ProgramError.InvalidArgument, h)
  else
    ok (core.result.Result.Err
      solana_program_error.ProgramError.MissingRequiredSignature, h)

set_option linter.unusedVariables false in
/-- [basalt::entry::array::{impl core::ops::function::FnOnce<(core::array::TryFromSliceError,),
    solana_program_error::ProgramError> for basalt::entry::array::{closure}<N>}::call_once]:
    Source: 'src/entry.rs', lines 426:17-426:57 -/
def
  entry.array.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorProgramError.call_once
  {N : Std.Usize} (c : entry.array.closure N)
  (tupled_args : core.array.TryFromSliceError) :
  Result solana_program_error.ProgramError
  := do
  ok solana_program_error.ProgramError.InvalidInstructionData

/-- Trait implementation: [basalt::entry::array::{impl
    core::ops::function::FnOnce<(core::array::TryFromSliceError,),
    solana_program_error::ProgramError> for basalt::entry::array::{closure}<N>}]
    Source: 'src/entry.rs', lines 426:17-426:57 -/
@[reducible]
def
  entry.array.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorProgramError
  (N : Std.Usize) : core.ops.function.FnOnce (entry.array.closure N)
  core.array.TryFromSliceError solana_program_error.ProgramError := {
  call_once :=
    entry.array.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorProgramError.call_once
}

/-- [basalt::entry::array]:
    Source: 'src/entry.rs', lines 423:0-427:1 -/
def entry.array
  (N : Std.Usize) (bytes : Slice Std.U8) :
  Result (core.result.Result (Array Std.U8 N)
    solana_program_error.ProgramError)
  := do
  let r ← core.array.TryFromSharedArraySlice.try_from N bytes
  core.result.Result.map_err
    (entry.array.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorProgramError
    N) r ()

/-- [basalt::entry::refuse]:
    Source: 'src/entry.rs', lines 142:0-152:1 -/
def entry.refuse
  (refusal : basalt_core.Refusal) :
  Result solana_program_error.ProgramError
  := do
  match refusal with
  | basalt_core.Refusal.Amount =>
    ok solana_program_error.ProgramError.InvalidArgument
  | basalt_core.Refusal.Expired =>
    ok solana_program_error.ProgramError.InvalidArgument
  | basalt_core.Refusal.Nonce =>
    ok solana_program_error.ProgramError.InvalidAccountData
  | basalt_core.Refusal.NonceExhausted =>
    ok solana_program_error.ProgramError.ArithmeticOverflow
  | basalt_core.Refusal.Funds =>
    ok solana_program_error.ProgramError.InsufficientFunds
  | basalt_core.Refusal.Overflow =>
    ok solana_program_error.ProgramError.ArithmeticOverflow
  | basalt_core.Refusal.Signature =>
    ok (solana_program_error.ProgramError.Custom entry.INVALID_SIGNATURE)
  | basalt_core.Refusal.Plan =>
    ok solana_program_error.ProgramError.InvalidArgument
  | basalt_core.Refusal.Meta =>
    ok solana_program_error.ProgramError.InvalidArgument

set_option linter.unusedVariables false in
/-- [basalt::entry::{impl core::ops::function::FnOnce<(basalt_core::Refusal,),
    solana_program_error::ProgramError> for basalt::entry::refuse}::call_once]:
    Source: 'src/entry.rs', lines 142:0-152:1 -/
def P.Insts.CoreOpsFunctionFnOnceTupleRefusalProgramError.call_once
  (f : basalt_core.Refusal → Result solana_program_error.ProgramError)
  (r : basalt_core.Refusal) :
  Result solana_program_error.ProgramError
  := do
  entry.refuse r

/-- Trait implementation: [basalt::entry::{impl core::ops::function::FnOnce<(basalt_core::Refusal,),
    solana_program_error::ProgramError> for basalt::entry::refuse}]
    Source: 'src/entry.rs', lines 142:0-152:1 -/
@[reducible]
def P.Insts.CoreOpsFunctionFnOnceTupleRefusalProgramError :
  core.ops.function.FnOnce (basalt_core.Refusal → Result
  solana_program_error.ProgramError) basalt_core.Refusal
  solana_program_error.ProgramError := {
  call_once := P.Insts.CoreOpsFunctionFnOnceTupleRefusalProgramError.call_once
}

/-- [basalt::entry::close]:
    Source: 'src/entry.rs', lines 640:0-656:1 -/
def entry.close
  {H : Type _} {Clause0_Account : Type _} {Clause0_Call : Type _} {Clause0_Rent
  : Type _} {Clause0_ReadGuard : Type _} {Clause0_WriteGuard : Type _}
  (RuntimeInst : entry.Runtime H Clause0_Account Clause0_Call Clause0_Rent
  Clause0_ReadGuard Clause0_WriteGuard) (h : H) (sponsor : Clause0_Account)
  (receipt : Clause0_Account) (fields : Slice Std.U8) :
  Result ((core.result.Result Unit solana_program_error.ProgramError) × H)
  := do
  let r ← entry.array 16#usize fields
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, h1) ← entry.sponsored RuntimeInst h sponsor receipt val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let b ← RuntimeInst.writable h1 sponsor
      if b
      then
        let i ← RuntimeInst.lamports h1 sponsor
        let i1 ← RuntimeInst.lamports h1 receipt
        let r2 ← basalt_core.refund i i1
        let r3 ←
          core.result.Result.map_err
            P.Insts.CoreOpsFunctionFnOnceTupleRefusalProgramError r2
            (entry.refuse)
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let h2 ← RuntimeInst.set_lamports h1 sponsor val1
          RuntimeInst.close_account h2 receipt
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame solana_program_error.ProgramError)
              residual
          ok (r4, h1)
      else
        ok (core.result.Result.Err
          solana_program_error.ProgramError.InvalidArgument, h1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame solana_program_error.ProgramError)
          residual
      ok (r2, h1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame solana_program_error.ProgramError) residual
    ok (r1, h)

/-- [basalt::entry::advance]:
    Source: 'src/entry.rs', lines 622:0-638:1 -/
def entry.advance
  {H : Type _} {Clause0_Account : Type _} {Clause0_Call : Type _} {Clause0_Rent
  : Type _} {Clause0_ReadGuard : Type _} {Clause0_WriteGuard : Type _}
  (RuntimeInst : entry.Runtime H Clause0_Account Clause0_Call Clause0_Rent
  Clause0_ReadGuard Clause0_WriteGuard) (h : H) (sponsor : Clause0_Account)
  (receipt : Clause0_Account) (fields : Slice Std.U8) :
  Result ((core.result.Result Unit solana_program_error.ProgramError) × H)
  := do
  let i := Slice.len fields
  if i < 16#usize
  then
    ok (core.result.Result.Err
      solana_program_error.ProgramError.InvalidInstructionData, h)
  else
    let (seed, layers) ← core.slice.Slice.split_at fields 16#usize
    let r ← entry.array 16#usize seed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, h1) ← entry.sponsored RuntimeInst h sponsor receipt val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r2, h2) ← RuntimeInst.borrow_mut h1 receipt
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (s, bytes_mut_back) ← RuntimeInst.bytes_mut val1
          let (result, s1) ← RuntimeInst.receipt_step s layers
          let val2 := bytes_mut_back s1
          let h3 ← RuntimeInst.release_mut h2 val2
          ok (result, h3)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let result ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame solana_program_error.ProgramError)
              residual
          ok (result, h2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let result ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame solana_program_error.ProgramError)
            residual
        ok (result, h1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let result ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame solana_program_error.ProgramError)
          residual
      ok (result, h)

/-- [basalt::entry::begin::MALFORMED]
    Source: 'src/entry.rs', lines 600:4-600:73 -/
@[global_simps, irreducible]
def entry.begin.MALFORMED : solana_program_error.ProgramError :=
  solana_program_error.ProgramError.InvalidInstructionData

/-- [basalt::entry::begin]:
    Source: 'src/entry.rs', lines 594:0-620:1 -/
def entry.begin
  {H : Type _} {Clause0_Account : Type _} {Clause0_Call : Type _} {Clause0_Rent
  : Type _} {Clause0_ReadGuard : Type _} {Clause0_WriteGuard : Type _}
  (RuntimeInst : entry.Runtime H Clause0_Account Clause0_Call Clause0_Rent
  Clause0_ReadGuard Clause0_WriteGuard) (h : H) (sponsor : Clause0_Account)
  (receipt : Clause0_Account) (fields : Slice Std.U8) :
  Result ((core.result.Result Unit solana_program_error.ProgramError) × H)
  := do
  let i := Slice.len fields
  let i1 ← 48#usize + basalt_slh.HEAD_LEN
  let i2 ← i1 + 1#usize
  if i < i2
  then ok (core.result.Result.Err entry.begin.MALFORMED, h)
  else
    let (seed, rest) ← core.slice.Slice.split_at fields 16#usize
    let r ← entry.array 16#usize seed
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (key, rest1) ← core.slice.Slice.split_at rest 32#usize
      let r1 ← entry.array 32#usize key
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (head, rest2) ←
          core.slice.Slice.split_at rest1 basalt_slh.HEAD_LEN
        let i3 ← Slice.index_usize rest2 0#usize
        let context_len ← lift (core.convert.num.FromUsizeU8.from i3)
        let rest3 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) rest2
            { start := 1#usize }
        let i4 := Slice.len rest3
        if context_len > i4
        then ok (core.result.Result.Err entry.begin.MALFORMED, h)
        else
          let (context, message) ←
            core.slice.Slice.split_at rest3 context_len
          let (r2, h1) ← entry.sponsored RuntimeInst h sponsor receipt val
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (r3, h2) ← RuntimeInst.borrow_mut h1 receipt
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let (s, bytes_mut_back) ← RuntimeInst.bytes_mut val2
              let (result, s1) ←
                RuntimeInst.receipt_start s val1 context message head
              let val3 := bytes_mut_back s1
              let h3 ← RuntimeInst.release_mut h2 val3
              ok (result, h3)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let result ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame
                  solana_program_error.ProgramError) residual
              ok (result, h2)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let result ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame solana_program_error.ProgramError)
                residual
            ok (result, h1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let result ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame solana_program_error.ProgramError)
            residual
        ok (result, h)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let result ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame solana_program_error.ProgramError)
          residual
      ok (result, h)

/-- [basalt::entry::word]:
    Source: 'src/entry.rs', lines 240:0-242:1 -/
def entry.word
  (bytes : Slice Std.U8) :
  Result (core.result.Result Std.U64 solana_program_error.ProgramError)
  := do
  let r ← entry.array 8#usize bytes
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (core.num.U64.from_le_bytes val)
    ok (core.result.Result.Ok i)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      Std.U64 (core.convert.FromSame solana_program_error.ProgramError)
      residual

/-- [basalt::entry::plan_fields]:
    Source: 'src/entry.rs', lines 488:0-495:1 -/
def entry.plan_fields
  (fields : Slice Std.U8) :
  Result (core.result.Result (Std.U64 × Std.U64 × (Array Std.U8 32#usize))
    solana_program_error.ProgramError)
  := do
  let i := Slice.len fields
  if i != 48#usize
  then
    ok (core.result.Result.Err
      solana_program_error.ProgramError.InvalidInstructionData)
  else
    let (first, rest) ← core.slice.Slice.split_at fields 8#usize
    let (second, head) ← core.slice.Slice.split_at rest 8#usize
    let r ← entry.word first
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ← entry.word second
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let r2 ← entry.array 32#usize head
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          ok (core.result.Result.Ok (val, val1, val2))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            (Std.U64 × Std.U64 × (Array Std.U8 32#usize))
            (core.convert.FromSame solana_program_error.ProgramError) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          (Std.U64 × Std.U64 × (Array Std.U8 32#usize))
          (core.convert.FromSame solana_program_error.ProgramError) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Std.U64 × Std.U64 × (Array Std.U8 32#usize)) (core.convert.FromSame
        solana_program_error.ProgramError) residual

/-- [basalt::entry::payee]:
    Source: 'src/entry.rs', lines 233:0-238:1 -/
def entry.payee
  {H : Type _} {Clause0_Account : Type _} {Clause0_Call : Type _} {Clause0_Rent
  : Type _} {Clause0_ReadGuard : Type _} {Clause0_WriteGuard : Type _}
  (RuntimeInst : entry.Runtime H Clause0_Account Clause0_Call Clause0_Rent
  Clause0_ReadGuard Clause0_WriteGuard) (h : H) (vault : Clause0_Account)
  (recipient : Clause0_Account) :
  Result (core.result.Result Unit solana_program_error.ProgramError)
  := do
  let b ← RuntimeInst.writable h vault
  if b
  then
    let b1 ← RuntimeInst.writable h recipient
    if b1
    then
      let b2 ← RuntimeInst.executable h recipient
      if b2
      then
        ok (core.result.Result.Err
          solana_program_error.ProgramError.InvalidArgument)
      else ok (core.result.Result.Ok ())
    else
      ok (core.result.Result.Err
        solana_program_error.ProgramError.InvalidArgument)
  else
    ok (core.result.Result.Err
      solana_program_error.ProgramError.InvalidArgument)

/-- [basalt::entry::store]:
    Source: 'src/entry.rs', lines 203:0-212:1 -/
def entry.store
  {H : Type _} {Clause0_Account : Type _} {Clause0_Call : Type _} {Clause0_Rent
  : Type _} {Clause0_ReadGuard : Type _} {Clause0_WriteGuard : Type _}
  (RuntimeInst : entry.Runtime H Clause0_Account Clause0_Call Clause0_Rent
  Clause0_ReadGuard Clause0_WriteGuard) (h : H) (account : Clause0_Account)
  (vault : basalt_core.Vault) :
  Result ((core.result.Result Unit solana_program_error.ProgramError) × H)
  := do
  let (r, h1) ← RuntimeInst.borrow_mut h account
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (s, bytes_mut_back) ← RuntimeInst.bytes_mut val
    let (written, s1) ← basalt_core.encode s vault
    let val1 := bytes_mut_back s1
    let h2 ← RuntimeInst.release_mut h1 val1
    if written
    then ok (core.result.Result.Ok (), h2)
    else
      ok (core.result.Result.Err
        solana_program_error.ProgramError.InvalidAccountData, h2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame solana_program_error.ProgramError) residual
    ok (r1, h1)

/-- [basalt::entry::load]:
    Source: 'src/entry.rs', lines 173:0-201:1 -/
def entry.load
  {H : Type _} {Clause0_Account : Type _} {Clause0_Call : Type _} {Clause0_Rent
  : Type _} {Clause0_ReadGuard : Type _} {Clause0_WriteGuard : Type _}
  (RuntimeInst : entry.Runtime H Clause0_Account Clause0_Call Clause0_Rent
  Clause0_ReadGuard Clause0_WriteGuard) (h : H) (account : Clause0_Account) :
  Result ((core.result.Result entry.Loaded solana_program_error.ProgramError)
    × H)
  := do
  let b ← RuntimeInst.owned h account
  if b
  then
    let b1 ← RuntimeInst.executable h account
    if b1
    then
      ok (core.result.Result.Err
        solana_program_error.ProgramError.InvalidAccountData, h)
    else
      let (r, h1) ← RuntimeInst.borrow h account
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s ← RuntimeInst.bytes val
        let record ← basalt_core.decode s
        let h2 ← RuntimeInst.release h1 val
        let r1 ←
          core.option.Option.ok_or record
            solana_program_error.ProgramError.InvalidAccountData
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let s1 ← lift (Array.to_slice val1.domain)
          let s2 ← lift (Array.to_slice val1.key)
          let s3 ← lift (Array.to_slice (Array.make 1#usize [ val1.bump ]))
          let s4 ←
            lift (Array.to_slice
              (Array.make 4#usize [ entry.SEED, s1, s2, s3 ]))
          let o ← RuntimeInst.derive h2 s4
          let r2 ←
            core.option.Option.ok_or o
              solana_program_error.ProgramError.InvalidSeeds
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let a ← RuntimeInst.address h2 account
            let b2 ←
              core.cmp.impls.PartialEqShared.ne
                (Array.Insts.CoreCmpPartialEqArray 32#usize
                core.cmp.PartialEqU8) a val2
            if b2
            then
              ok (core.result.Result.Err
                solana_program_error.ProgramError.InvalidSeeds, h2)
            else
              let i ← RuntimeInst.lamports h2 account
              ok (core.result.Result.Ok
                {
                  vault :=
                    {
                      lamports := i,
                      nonce := val1.nonce,
                      extended := val1.extended,
                      head := val1.head,
                      expiry := val1.expiry
                    },
                  domain := val1.domain,
                  key := val1.key,
                  bump := (Array.make 1#usize [ val1.bump ])
                }, h2)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                entry.Loaded (core.convert.FromSame
                solana_program_error.ProgramError) residual
            ok (r3, h2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              entry.Loaded (core.convert.FromSame
              solana_program_error.ProgramError) residual
          ok (r2, h2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            entry.Loaded (core.convert.FromSame
            solana_program_error.ProgramError) residual
        ok (r1, h1)
  else
    ok (core.result.Result.Err
      solana_program_error.ProgramError.InvalidAccountData, h)

/-- [basalt::entry::{basalt::entry::Loaded}::scope]:
    Source: 'src/entry.rs', lines 162:4-169:5 -/
def entry.Loaded.scope
  {H : Type _} {Clause0_Account : Type _} {Clause0_Call : Type _} {Clause0_Rent
  : Type _} {Clause0_ReadGuard : Type _} {Clause0_WriteGuard : Type _}
  (RuntimeInst : entry.Runtime H Clause0_Account Clause0_Call Clause0_Rent
  Clause0_ReadGuard Clause0_WriteGuard) (self : entry.Loaded) (h : H)
  (vault : Clause0_Account) :
  Result basalt_core.Scope
  := do
  let a ← RuntimeInst.program_id h
  let a1 ← RuntimeInst.address h vault
  ok { domain := self.domain, program := a, vault := a1, key := self.key }

/-- [basalt::entry::claim]:
    Source: 'src/entry.rs', lines 526:0-561:1 -/
def entry.claim
  {H : Type _} {Clause0_Account : Type _} {Clause0_Call : Type _} {Clause0_Rent
  : Type _} {Clause0_ReadGuard : Type _} {Clause0_WriteGuard : Type _}
  (RuntimeInst : entry.Runtime H Clause0_Account Clause0_Call Clause0_Rent
  Clause0_ReadGuard Clause0_WriteGuard) (h : H) (vault : Clause0_Account)
  (recipient : Clause0_Account) (fields : Slice Std.U8) :
  Result ((core.result.Result Unit solana_program_error.ProgramError) × H)
  := do
  let r ← entry.plan_fields fields
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue t =>
    let (amount, nonce, next) := t
    let r1 ← entry.payee RuntimeInst h vault recipient
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r2, h1) ← entry.load RuntimeInst h vault
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s ← entry.Loaded.scope RuntimeInst val h1 vault
        let a ← RuntimeInst.address h1 recipient
        let message ←
          basalt_core.pay_message s a amount nonce val.vault.expiry next
        let i ← RuntimeInst.lamports h1 recipient
        let r3 ← RuntimeInst.rent h1
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let i1 ← RuntimeInst.data_len h1 vault
          let r4 ← RuntimeInst.minimum h1 val1 i1
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let r5 ← RuntimeInst.clock h1
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let s1 ← lift (Array.to_slice message)
              let s2 ← lift (Array.to_slice (Array.make 1#usize [ s1 ]))
              let a1 ← RuntimeInst.hash h1 s2
              let r6 ←
                basalt_core.claim val.vault
                  { amount, nonce, recipient_lamports := i, rent_floor := val2
                  } next val3 a1
              let r7 ←
                core.result.Result.map_err
                  P.Insts.CoreOpsFunctionFnOnceTupleRefusalProgramError r6
                  (entry.refuse)
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r7
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let (r8, h2) ← entry.store RuntimeInst h1 vault val4.vault
                let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r8
                match cf7 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let h3 ←
                    RuntimeInst.set_lamports h2 vault val4.vault.lamports
                  let h4 ←
                    RuntimeInst.set_lamports h3 recipient
                      val4.recipient_lamports
                  ok (core.result.Result.Ok (), h4)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r9 ←
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      Unit (core.convert.FromSame
                      solana_program_error.ProgramError) residual
                  ok (r9, h2)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r8 ←
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    Unit (core.convert.FromSame
                    solana_program_error.ProgramError) residual
                ok (r8, h1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame
                  solana_program_error.ProgramError) residual
              ok (r6, h1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame solana_program_error.ProgramError)
                residual
            ok (r5, h1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame solana_program_error.ProgramError)
              residual
          ok (r4, h1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame solana_program_error.ProgramError)
            residual
        ok (r3, h1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame solana_program_error.ProgramError)
          residual
      ok (r2, h)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame solana_program_error.ProgramError) residual
    ok (r1, h)

/-- [basalt::entry::signed]:
    Source: 'src/entry.rs', lines 215:0-231:1 -/
def entry.signed
  {H : Type _} {Clause0_Account : Type _} {Clause0_Call : Type _} {Clause0_Rent
  : Type _} {Clause0_ReadGuard : Type _} {Clause0_WriteGuard : Type _}
  (RuntimeInst : entry.Runtime H Clause0_Account Clause0_Call Clause0_Rent
  Clause0_ReadGuard Clause0_WriteGuard) (h : H) (receipt : Clause0_Account)
  (key : Array Std.U8 32#usize) (parts : Slice (Slice Std.U8)) :
  Result ((core.result.Result Bool solana_program_error.ProgramError) × H)
  := do
  let b ← RuntimeInst.owned h receipt
  if b
  then
    let s ← lift (Array.to_slice basalt_core.WALLET_CONTEXT)
    let a ← RuntimeInst.hash h parts
    let s1 ← lift (Array.to_slice a)
    let o ← RuntimeInst.binding h s s1
    let r ←
      core.option.Option.ok_or o
        solana_program_error.ProgramError.InvalidArgument
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, h1) ← RuntimeInst.borrow h receipt
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s2 ← RuntimeInst.bytes val1
        let valid ← RuntimeInst.proves s2 key val
        let h2 ← RuntimeInst.release h1 val1
        ok (core.result.Result.Ok valid, h2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Bool (core.convert.FromSame solana_program_error.ProgramError)
            residual
        ok (r2, h1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Bool (core.convert.FromSame solana_program_error.ProgramError)
          residual
      ok (r1, h)
  else ok (core.result.Result.Ok false, h)

/-- [basalt::entry::authorize]:
    Source: 'src/entry.rs', lines 497:0-524:1 -/
def entry.authorize
  {H : Type _} {Clause0_Account : Type _} {Clause0_Call : Type _} {Clause0_Rent
  : Type _} {Clause0_ReadGuard : Type _} {Clause0_WriteGuard : Type _}
  (RuntimeInst : entry.Runtime H Clause0_Account Clause0_Call Clause0_Rent
  Clause0_ReadGuard Clause0_WriteGuard) (h : H) (vault : Clause0_Account)
  (receipt : Clause0_Account) (fields : Slice Std.U8) :
  Result ((core.result.Result Unit solana_program_error.ProgramError) × H)
  := do
  let r ← entry.plan_fields fields
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue t =>
    let (nonce, expiry, head) := t
    let b ← RuntimeInst.writable h vault
    if b
    then
      let (r1, h1) ← entry.load RuntimeInst h vault
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s ← entry.Loaded.scope RuntimeInst val h1 vault
        let message ← basalt_core.plan_message s nonce expiry head
        let s1 ← lift (Array.to_slice message)
        let s2 ← lift (Array.to_slice (Array.make 1#usize [ s1 ]))
        let (r2, h2) ← entry.signed RuntimeInst h1 receipt val.key s2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let r3 ← RuntimeInst.clock h2
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let r4 ← RuntimeInst.rent h2
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let r5 ← RuntimeInst.minimum h2 val3 basalt_core.PLAN_VAULT_LEN
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let r6 ←
                  basalt_core.authorize val.vault nonce expiry head val2 val4
                    val1
                let r7 ←
                  core.result.Result.map_err
                    P.Insts.CoreOpsFunctionFnOnceTupleRefusalProgramError r6
                    (entry.refuse)
                let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r7
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue val5 =>
                  if val5.extended
                  then
                    let i ← RuntimeInst.data_len h2 vault
                    if i = basalt_core.VAULT_LEN
                    then
                      let (r8, h3) ←
                        RuntimeInst.resize h2 vault basalt_core.PLAN_VAULT_LEN
                      let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r8
                      match cf7 with
                      | core.ops.control_flow.ControlFlow.Continue _ =>
                        entry.store RuntimeInst h3 vault val5
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r9 ←
                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                            Unit (core.convert.FromSame
                            solana_program_error.ProgramError) residual
                        ok (r9, h3)
                    else entry.store RuntimeInst h2 vault val5
                  else entry.store RuntimeInst h2 vault val5
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r8 ←
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      Unit (core.convert.FromSame
                      solana_program_error.ProgramError) residual
                  ok (r8, h2)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r6 ←
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    Unit (core.convert.FromSame
                    solana_program_error.ProgramError) residual
                ok (r6, h2)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r5 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame
                  solana_program_error.ProgramError) residual
              ok (r5, h2)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame solana_program_error.ProgramError)
                residual
            ok (r4, h2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame solana_program_error.ProgramError)
              residual
          ok (r3, h2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame solana_program_error.ProgramError)
            residual
        ok (r2, h1)
    else
      ok (core.result.Result.Err
        solana_program_error.ProgramError.InvalidArgument, h)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame solana_program_error.ProgramError) residual
    ok (r1, h)

/-- [basalt::entry::initialize]:
    Source: 'src/entry.rs', lines 429:0-486:1 -/
def entry.initialize
  {H : Type _} {Clause0_Account : Type _} {Clause0_Call : Type _} {Clause0_Rent
  : Type _} {Clause0_ReadGuard : Type _} {Clause0_WriteGuard : Type _}
  (RuntimeInst : entry.Runtime H Clause0_Account Clause0_Call Clause0_Rent
  Clause0_ReadGuard Clause0_WriteGuard) (h : H) (payer : Clause0_Account)
  (vault : Clause0_Account) (system : Clause0_Account) (fields : Slice Std.U8)
  :
  Result ((core.result.Result Unit solana_program_error.ProgramError) × H)
  := do
  let i := Slice.len fields
  if i != 64#usize
  then
    ok (core.result.Result.Err
      solana_program_error.ProgramError.InvalidInstructionData, h)
  else
    let (domain, key) ← core.slice.Slice.split_at fields 32#usize
    let r ← entry.array 32#usize domain
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ← entry.array 32#usize key
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let b ← RuntimeInst.signer h payer
        if b
        then
          let b1 ← RuntimeInst.writable h payer
          if b1
          then
            let b2 ← RuntimeInst.writable h vault
            if b2
            then
              let b3 ← RuntimeInst.writable h system
              if b3
              then
                ok (core.result.Result.Err
                  solana_program_error.ProgramError.InvalidArgument, h)
              else
                let a ← RuntimeInst.address h system
                let a1 ← RuntimeInst.system_id h
                let b4 ←
                  core.cmp.impls.PartialEqShared.ne
                    (Array.Insts.CoreCmpPartialEqArray 32#usize
                    core.cmp.PartialEqU8) a a1
                if b4
                then
                  ok (core.result.Result.Err
                    solana_program_error.ProgramError.IncorrectProgramId, h)
                else
                  let b5 ← RuntimeInst.executable h system
                  if b5
                  then
                    let b6 ← RuntimeInst.system_owned h vault
                    if b6
                    then
                      let i1 ← RuntimeInst.data_len h vault
                      if i1 != 0#usize
                      then
                        ok (core.result.Result.Err
                          solana_program_error.ProgramError.InvalidAccountData,
                          h)
                      else
                        let b7 ← RuntimeInst.executable h vault
                        if b7
                        then
                          ok (core.result.Result.Err
                            solana_program_error.ProgramError.InvalidAccountData,
                            h)
                        else
                          let a2 := Array.repeat 32#usize 0#u8
                          let b8 ←
                            core.array.equality.PartialEqArray.eq
                              core.cmp.PartialEqU8 val a2
                          if b8
                          then
                            ok (core.result.Result.Err
                              solana_program_error.ProgramError.InvalidArgument,
                              h)
                          else
                            let a3 := Array.repeat 32#usize 0#u8
                            let b9 ←
                              core.array.equality.PartialEqArray.eq
                                core.cmp.PartialEqU8 val1 a3
                            if b9
                            then
                              ok (core.result.Result.Err
                                solana_program_error.ProgramError.InvalidArgument,
                                h)
                            else
                              let s ← lift (Array.to_slice val)
                              let s1 ← lift (Array.to_slice val1)
                              let s2 ←
                                lift (Array.to_slice
                                  (Array.make 3#usize [ entry.SEED, s, s1 ]))
                              let o ← RuntimeInst.find h s2
                              let r2 ←
                                core.option.Option.ok_or o
                                  solana_program_error.ProgramError.InvalidSeeds
                              let cf2 ←
                                core.result.Result.Insts.CoreOpsTry.branch r2
                              match cf2 with
                              | core.ops.control_flow.ControlFlow.Continue val2
                                =>
                                let (address, bump) := val2
                                let a4 ← RuntimeInst.address h vault
                                let b10 ←
                                  core.cmp.impls.PartialEqShared.ne
                                    (Array.Insts.CoreCmpPartialEqArray 32#usize
                                    core.cmp.PartialEqU8) a4 address
                                if b10
                                then
                                  ok (core.result.Result.Err
                                    solana_program_error.ProgramError.InvalidSeeds,
                                    h)
                                else
                                  let s3 ← lift (Array.to_slice val)
                                  let s4 ← lift (Array.to_slice val1)
                                  let s5 ←
                                    lift (Array.to_slice
                                      (Array.make 1#usize [ bump ]))
                                  let r3 ← RuntimeInst.rent h
                                  let cf3 ←
                                    core.result.Result.Insts.CoreOpsTry.branch
                                      r3
                                  match cf3 with
                                  | core.ops.control_flow.ControlFlow.Continue
                                    val3 =>
                                    let r4 ←
                                      RuntimeInst.minimum h val3
                                        basalt_core.VAULT_LEN
                                    let cf4 ←
                                      core.result.Result.Insts.CoreOpsTry.branch
                                        r4
                                    match cf4 with
                                    |
                                      core.ops.control_flow.ControlFlow.Continue
                                      val4 =>
                                      let rent ←
                                        lift (core.cmp.impls.OrdU64.max val4
                                          1#u64)
                                      let i2 ← RuntimeInst.lamports h vault
                                      let top_up ←
                                        lift (core.num.U64.saturating_sub rent
                                          i2)
                                      if top_up > 0#u64
                                      then
                                        let (r5, h1) ←
                                          RuntimeInst.transfer h payer vault
                                            top_up
                                        let cf5 ←
                                          core.result.Result.Insts.CoreOpsTry.branch
                                            r5
                                        match cf5 with
                                        |
                                          core.ops.control_flow.ControlFlow.Continue
                                          _ =>
                                          let i3 ←
                                            lift (UScalar.cast .U64
                                              basalt_core.VAULT_LEN)
                                          let (r6, h2) ←
                                            RuntimeInst.allocate h1 vault i3
                                              (Array.make 4#usize [
                                                entry.SEED, s3, s4, s5
                                                ])
                                          let cf6 ←
                                            core.result.Result.Insts.CoreOpsTry.branch
                                              r6
                                          match cf6 with
                                          |
                                            core.ops.control_flow.ControlFlow.Continue
                                            _ =>
                                            let (r7, h3) ←
                                              RuntimeInst.assign h2 vault
                                                (Array.make 4#usize [
                                                  entry.SEED, s3, s4, s5
                                                  ])
                                            let cf7 ←
                                              core.result.Result.Insts.CoreOpsTry.branch
                                                r7
                                            match cf7 with
                                            |
                                              core.ops.control_flow.ControlFlow.Continue
                                              _ =>
                                              let b11 ←
                                                RuntimeInst.owned h3 vault
                                              if b11
                                              then
                                                let i4 ←
                                                  RuntimeInst.data_len h3 vault
                                                if i4 != basalt_core.VAULT_LEN
                                                then
                                                  ok (core.result.Result.Err
                                                    InvalidAccountData,
                                                    h3)
                                                else
                                                  let i5 ←
                                                    RuntimeInst.lamports h3
                                                      vault
                                                  if i5 < rent
                                                  then
                                                    ok (core.result.Result.Err
                                                      InvalidAccountData,
                                                      h3)
                                                  else
                                                    let (r8, h4) ←
                                                      RuntimeInst.borrow_mut h3
                                                        vault
                                                    let cf8 ←
                                                      core.result.Result.Insts.CoreOpsTry.branch
                                                        r8
                                                    match cf8 with
                                                    |
                                                      core.ops.control_flow.ControlFlow.Continue
                                                      val5 =>
                                                      let (state,
                                                        bytes_mut_back) ←
                                                        RuntimeInst.bytes_mut
                                                          val5
                                                      let (s6, index_mut_back)
                                                        ←
                                                        core.slice.index.Slice.index_mut
                                                          (SliceIndexRangeToUsizeSlice
                                                          Std.U8) state
                                                          { «end» := 8#usize
                                                          }
                                                      let s7 ←
                                                        lift (Array.to_slice
                                                          basalt_core.MAGIC)
                                                      let s8 ←
                                                        core.slice.Slice.copy_from_slice
                                                          core.marker.CopyU8 s6
                                                          s7
                                                      let state1 :=
                                                        index_mut_back s8
                                                      let (s9, index_mut_back1)
                                                        ←
                                                        core.slice.index.Slice.index_mut
                                                          (SliceIndexRangeUsizeSlice
                                                          Std.U8) state1
                                                          {
                                                            start := 8#usize,
                                                            «end» := 40#usize
                                                          }
                                                      let s10 ←
                                                        lift (Array.to_slice
                                                          val)
                                                      let s11 ←
                                                        core.slice.Slice.copy_from_slice
                                                          core.marker.CopyU8 s9
                                                          s10
                                                      let state2 :=
                                                        index_mut_back1 s11
                                                      let (s12,
                                                        index_mut_back2) ←
                                                        core.slice.index.Slice.index_mut
                                                          (SliceIndexRangeUsizeSlice
                                                          Std.U8) state2
                                                          {
                                                            start := 40#usize,
                                                            «end» := 72#usize
                                                          }
                                                      let s13 ←
                                                        lift (Array.to_slice
                                                          val1)
                                                      let s14 ←
                                                        core.slice.Slice.copy_from_slice
                                                          core.marker.CopyU8
                                                          s12 s13
                                                      let state3 :=
                                                        index_mut_back2 s14
                                                      let (s15,
                                                        index_mut_back3) ←
                                                        core.slice.index.Slice.index_mut
                                                          (SliceIndexRangeUsizeSlice
                                                          Std.U8) state3
                                                          {
                                                            start := 72#usize,
                                                            «end» := 80#usize
                                                          }
                                                      let s16 ←
                                                        core.slice.Slice.fill
                                                          core.clone.CloneU8
                                                          s15 0#u8
                                                      let i6 ←
                                                        Array.index_usize
                                                          (Array.make 1#usize [
                                                            bump
                                                            ]) 0#usize
                                                      let state4 :=
                                                        index_mut_back3 s16
                                                      let state5 ←
                                                        Slice.update state4
                                                          80#usize i6
                                                      let val6 :=
                                                        bytes_mut_back state5
                                                      let h5 ←
                                                        RuntimeInst.release_mut
                                                          h4 val6
                                                      ok (core.result.Result.Ok
                                                        (), h5)
                                                    |
                                                      core.ops.control_flow.ControlFlow.Break
                                                      residual =>
                                                      let r9 ←
                                                        from_residual
                                                          Unit
                                                          (core.convert.FromSame
                                                          solana_program_error.ProgramError)
                                                          residual
                                                      ok (r9, h4)
                                              else
                                                ok (core.result.Result.Err
                                                  InvalidAccountData,
                                                  h3)
                                            |
                                              core.ops.control_flow.ControlFlow.Break
                                              residual =>
                                              let r8 ←
                                                from_residual
                                                  Unit (core.convert.FromSame
                                                  solana_program_error.ProgramError)
                                                  residual
                                              ok (r8, h3)
                                          |
                                            core.ops.control_flow.ControlFlow.Break
                                            residual =>
                                            let r7 ←
                                              from_residual
                                                Unit (core.convert.FromSame
                                                solana_program_error.ProgramError)
                                                residual
                                            ok (r7, h2)
                                        |
                                          core.ops.control_flow.ControlFlow.Break
                                          residual =>
                                          let r6 ←
                                            from_residual
                                              Unit (core.convert.FromSame
                                              solana_program_error.ProgramError)
                                              residual
                                          ok (r6, h1)
                                      else
                                        let i3 ←
                                          lift (UScalar.cast .U64
                                            basalt_core.VAULT_LEN)
                                        let (r5, h1) ←
                                          RuntimeInst.allocate h vault i3
                                            (Array.make 4#usize [
                                              entry.SEED, s3, s4, s5
                                              ])
                                        let cf5 ←
                                          core.result.Result.Insts.CoreOpsTry.branch
                                            r5
                                        match cf5 with
                                        |
                                          core.ops.control_flow.ControlFlow.Continue
                                          _ =>
                                          let (r6, h2) ←
                                            RuntimeInst.assign h1 vault
                                              (Array.make 4#usize [
                                                entry.SEED, s3, s4, s5
                                                ])
                                          let cf6 ←
                                            core.result.Result.Insts.CoreOpsTry.branch
                                              r6
                                          match cf6 with
                                          |
                                            core.ops.control_flow.ControlFlow.Continue
                                            _ =>
                                            let b11 ←
                                              RuntimeInst.owned h2 vault
                                            if b11
                                            then
                                              let i4 ←
                                                RuntimeInst.data_len h2 vault
                                              if i4 != basalt_core.VAULT_LEN
                                              then
                                                ok (core.result.Result.Err
                                                  InvalidAccountData,
                                                  h2)
                                              else
                                                let i5 ←
                                                  RuntimeInst.lamports h2 vault
                                                if i5 < rent
                                                then
                                                  ok (core.result.Result.Err
                                                    InvalidAccountData,
                                                    h2)
                                                else
                                                  let (r7, h3) ←
                                                    RuntimeInst.borrow_mut h2
                                                      vault
                                                  let cf7 ←
                                                    core.result.Result.Insts.CoreOpsTry.branch
                                                      r7
                                                  match cf7 with
                                                  |
                                                    core.ops.control_flow.ControlFlow.Continue
                                                    val5 =>
                                                    let (state, bytes_mut_back)
                                                      ←
                                                      RuntimeInst.bytes_mut
                                                        val5
                                                    let (s6, index_mut_back)
                                                      ←
                                                      core.slice.index.Slice.index_mut
                                                        (SliceIndexRangeToUsizeSlice
                                                        Std.U8) state
                                                        { «end» := 8#usize }
                                                    let s7 ←
                                                      lift (Array.to_slice
                                                        basalt_core.MAGIC)
                                                    let s8 ←
                                                      core.slice.Slice.copy_from_slice
                                                        core.marker.CopyU8 s6
                                                        s7
                                                    let state1 :=
                                                      index_mut_back s8
                                                    let (s9, index_mut_back1)
                                                      ←
                                                      core.slice.index.Slice.index_mut
                                                        (core.slice.index.SliceIndexRangeUsizeSlice
                                                        Std.U8) state1
                                                        {
                                                          start := 8#usize,
                                                          «end» := 40#usize
                                                        }
                                                    let s10 ←
                                                      lift (Array.to_slice val)
                                                    let s11 ←
                                                      core.slice.Slice.copy_from_slice
                                                        core.marker.CopyU8 s9
                                                        s10
                                                    let state2 :=
                                                      index_mut_back1 s11
                                                    let (s12, index_mut_back2)
                                                      ←
                                                      core.slice.index.Slice.index_mut
                                                        (core.slice.index.SliceIndexRangeUsizeSlice
                                                        Std.U8) state2
                                                        {
                                                          start := 40#usize,
                                                          «end» := 72#usize
                                                        }
                                                    let s13 ←
                                                      lift (Array.to_slice
                                                        val1)
                                                    let s14 ←
                                                      core.slice.Slice.copy_from_slice
                                                        core.marker.CopyU8 s12
                                                        s13
                                                    let state3 :=
                                                      index_mut_back2 s14
                                                    let (s15, index_mut_back3)
                                                      ←
                                                      core.slice.index.Slice.index_mut
                                                        (core.slice.index.SliceIndexRangeUsizeSlice
                                                        Std.U8) state3
                                                        {
                                                          start := 72#usize,
                                                          «end» := 80#usize
                                                        }
                                                    let s16 ←
                                                      core.slice.Slice.fill
                                                        core.clone.CloneU8 s15
                                                        0#u8
                                                    let i6 ←
                                                      Array.index_usize
                                                        (Array.make 1#usize [
                                                          bump
                                                          ]) 0#usize
                                                    let state4 :=
                                                      index_mut_back3 s16
                                                    let state5 ←
                                                      Slice.update state4
                                                        80#usize i6
                                                    let val6 :=
                                                      bytes_mut_back state5
                                                    let h4 ←
                                                      RuntimeInst.release_mut
                                                        h3 val6
                                                    ok (core.result.Result.Ok
                                                      (), h4)
                                                  |
                                                    core.ops.control_flow.ControlFlow.Break
                                                    residual =>
                                                    let r8 ←
                                                      from_residual
                                                        Unit
                                                        (core.convert.FromSame
                                                        solana_program_error.ProgramError)
                                                        residual
                                                    ok (r8, h3)
                                            else
                                              ok (core.result.Result.Err
                                                InvalidAccountData,
                                                h2)
                                          |
                                            core.ops.control_flow.ControlFlow.Break
                                            residual =>
                                            let r7 ←
                                              from_residual
                                                Unit (core.convert.FromSame
                                                solana_program_error.ProgramError)
                                                residual
                                            ok (r7, h2)
                                        |
                                          core.ops.control_flow.ControlFlow.Break
                                          residual =>
                                          let r6 ←
                                            from_residual
                                              Unit (core.convert.FromSame
                                              solana_program_error.ProgramError)
                                              residual
                                          ok (r6, h1)
                                    | core.ops.control_flow.ControlFlow.Break
                                      residual =>
                                      let r5 ←
                                        from_residual
                                          Unit (core.convert.FromSame
                                          solana_program_error.ProgramError)
                                          residual
                                      ok (r5, h)
                                  | core.ops.control_flow.ControlFlow.Break
                                    residual =>
                                    let r4 ←
                                      from_residual
                                        Unit (core.convert.FromSame
                                        solana_program_error.ProgramError)
                                        residual
                                    ok (r4, h)
                              | core.ops.control_flow.ControlFlow.Break
                                residual =>
                                let r3 ←
                                  from_residual
                                    Unit (core.convert.FromSame
                                    solana_program_error.ProgramError) residual
                                ok (r3, h)
                    else
                      ok (core.result.Result.Err
                        solana_program_error.ProgramError.InvalidAccountData,
                        h)
                  else
                    ok (core.result.Result.Err
                      solana_program_error.ProgramError.IncorrectProgramId, h)
            else
              ok (core.result.Result.Err
                solana_program_error.ProgramError.InvalidArgument, h)
          else
            ok (core.result.Result.Err
              solana_program_error.ProgramError.InvalidArgument, h)
        else
          ok (core.result.Result.Err
            solana_program_error.ProgramError.MissingRequiredSignature, h)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame solana_program_error.ProgramError)
            residual
        ok (r2, h)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame solana_program_error.ProgramError)
          residual
      ok (r1, h)

/-- [basalt::entry::fill_call]: loop body 0:
    Source: 'src/entry.rs', lines 397:4-406:1 -/
@[rust_loop_body]
def entry.fill_call_loop.body
  {H : Type _} {Clause0_Account : Type _} {Clause0_Call : Type _} {Clause0_Rent
  : Type _} {Clause0_ReadGuard : Type _} {Clause0_WriteGuard : Type _}
  (RuntimeInst : entry.Runtime H Clause0_Account Clause0_Call Clause0_Rent
  Clause0_ReadGuard Clause0_WriteGuard) (accounts : Slice Clause0_Account)
  (metas : Slice Std.U8) (call : Clause0_Call) (i : Std.Usize) :
  Result (ControlFlow (Clause0_Call × Std.Usize) ((core.result.Result Unit
    solana_program_error.ProgramError) × Clause0_Call))
  := do
  let i1 := Slice.len metas
  if i < i1
  then
    if i < basalt_core.MAX_CPI_ACCOUNTS
    then
      let i2 ← Slice.index_usize metas i
      let i3 := Slice.len accounts
      let r ← basalt_core.meta i2 i3
      let r1 ←
        core.result.Result.map_err
          P.Insts.CoreOpsFunctionFnOnceTupleRefusalProgramError r
          (entry.refuse)
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let o ←
          core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice
            Clause0_Account) accounts val.index
        let r2 ←
          core.option.Option.ok_or o
            solana_program_error.ProgramError.InvalidArgument
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let call1 ←
            RuntimeInst.put_meta call i val1 val.writable val.signer
          let i4 ← i + 1#usize
          ok (cont (call1, i4))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame solana_program_error.ProgramError)
              residual
          ok (done (r3, call))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame solana_program_error.ProgramError)
            residual
        ok (done (r2, call))
    else ok (done (core.result.Result.Ok (), call))
  else ok (done (core.result.Result.Ok (), call))

/-- [basalt::entry::fill_call]: loop 0:
    Source: 'src/entry.rs', lines 397:4-406:1 -/
@[rust_loop]
def entry.fill_call_loop
  {H : Type _} {Clause0_Account : Type _} {Clause0_Call : Type _} {Clause0_Rent
  : Type _} {Clause0_ReadGuard : Type _} {Clause0_WriteGuard : Type _}
  (RuntimeInst : entry.Runtime H Clause0_Account Clause0_Call Clause0_Rent
  Clause0_ReadGuard Clause0_WriteGuard) (call : Clause0_Call)
  (accounts : Slice Clause0_Account) (metas : Slice Std.U8) (i : Std.Usize) :
  Result ((core.result.Result Unit solana_program_error.ProgramError) ×
    Clause0_Call)
  := do
  loop
    (fun (call1, i1) => entry.fill_call_loop.body RuntimeInst accounts metas
      call1 i1)
    (call, i)

/-- [basalt::entry::fill_call]:
    Source: 'src/entry.rs', lines 391:0-406:1 -/
@[reducible]
def entry.fill_call
  {H : Type _} {Clause0_Account : Type _} {Clause0_Call : Type _} {Clause0_Rent
  : Type _} {Clause0_ReadGuard : Type _} {Clause0_WriteGuard : Type _}
  (RuntimeInst : entry.Runtime H Clause0_Account Clause0_Call Clause0_Rent
  Clause0_ReadGuard Clause0_WriteGuard) (call : Clause0_Call)
  (accounts : Slice Clause0_Account) (metas : Slice Std.U8) :
  Result ((core.result.Result Unit solana_program_error.ProgramError) ×
    Clause0_Call)
  := do
  entry.fill_call_loop RuntimeInst call accounts metas 0#usize

/-- [basalt::entry::call]:
    Source: 'src/entry.rs', lines 410:0-421:1 -/
def entry.call
  {H : Type _} {Clause0_Account : Type _} {Clause0_Call : Type _} {Clause0_Rent
  : Type _} {Clause0_ReadGuard : Type _} {Clause0_WriteGuard : Type _}
  (RuntimeInst : entry.Runtime H Clause0_Account Clause0_Call Clause0_Rent
  Clause0_ReadGuard Clause0_WriteGuard) (h : H) (target : Clause0_Account)
  (accounts : Slice Clause0_Account) (metas : Slice Std.U8)
  (data : Slice Std.U8) (seeds : Array (Slice Std.U8) 4#usize) :
  Result ((core.result.Result Unit solana_program_error.ProgramError) × H)
  := do
  let call ← RuntimeInst.call_accounts target
  let (r, call1) ← entry.fill_call RuntimeInst call accounts metas
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i := Slice.len metas
    RuntimeInst.invoke h target call1 i data seeds
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Unit (core.convert.FromSame solana_program_error.ProgramError) residual
    ok (r1, h)

/-- [basalt::entry::fill_parts]: loop body 0:
    Source: 'src/entry.rs', lines 353:4-364:1 -/
@[rust_loop_body]
def entry.fill_parts_loop.body
  {H : Type _} {T3 : Type _} {Clause0_Account : Type _} {Clause0_Call : Type _}
  {Clause0_Rent : Type _} {Clause0_ReadGuard : Type _} {Clause0_WriteGuard :
  Type _} (RuntimeInst : entry.Runtime H Clause0_Account Clause0_Call
  Clause0_Rent Clause0_ReadGuard Clause0_WriteGuard) (HashPartsInst :
  entry.HashParts T3) (h : H) (accounts : Slice Clause0_Account)
  (flags : Array Std.U8 61#usize) (metas : Slice Std.U8) (parts : T3)
  (i : Std.Usize) (used : Std.Usize) :
  Result (ControlFlow (T3 × Std.Usize × Std.Usize) ((core.result.Result
    Std.Usize solana_program_error.ProgramError) × T3))
  := do
  let i1 := Slice.len metas
  if i < i1
  then
    if i < basalt_core.MAX_CPI_ACCOUNTS
    then
      let i2 ← Slice.index_usize metas i
      let i3 := Slice.len accounts
      let r ← basalt_core.meta i2 i3
      let r1 ←
        core.result.Result.map_err
          P.Insts.CoreOpsFunctionFnOnceTupleRefusalProgramError r
          (entry.refuse)
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let o ←
          core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice
            Clause0_Account) accounts val.index
        let r2 ←
          core.option.Option.ok_or o
            solana_program_error.ProgramError.InvalidArgument
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let a ← RuntimeInst.address h val1
          let s ← lift (Array.to_slice a)
          let parts1 ← HashPartsInst.put parts used s
          let i4 ← used + 1#usize
          let i5 ← i + 1#usize
          let s1 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) flags
              { start := i, «end» := i5 }
          let parts2 ← HashPartsInst.put parts1 i4 s1
          let used1 ← used + 2#usize
          ok (cont (parts2, i5, used1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Std.Usize (core.convert.FromSame
              solana_program_error.ProgramError) residual
          ok (done (r3, parts))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Std.Usize (core.convert.FromSame solana_program_error.ProgramError)
            residual
        ok (done (r2, parts))
    else ok (done (core.result.Result.Ok used, parts))
  else ok (done (core.result.Result.Ok used, parts))

/-- [basalt::entry::fill_parts]: loop 0:
    Source: 'src/entry.rs', lines 353:4-364:1 -/
@[rust_loop]
def entry.fill_parts_loop
  {H : Type _} {T3 : Type _} {Clause0_Account : Type _} {Clause0_Call : Type _}
  {Clause0_Rent : Type _} {Clause0_ReadGuard : Type _} {Clause0_WriteGuard :
  Type _} (RuntimeInst : entry.Runtime H Clause0_Account Clause0_Call
  Clause0_Rent Clause0_ReadGuard Clause0_WriteGuard) (HashPartsInst :
  entry.HashParts T3) (h : H) (parts : T3) (accounts : Slice Clause0_Account)
  (flags : Array Std.U8 61#usize) (metas : Slice Std.U8) (i : Std.Usize)
  (used : Std.Usize) :
  Result ((core.result.Result Std.Usize solana_program_error.ProgramError) ×
    T3)
  := do
  loop
    (fun (parts1, i1, used1) => entry.fill_parts_loop.body RuntimeInst
      HashPartsInst h accounts flags metas parts1 i1 used1)
    (parts, i, used)

/-- [basalt::entry::fill_parts]:
    Source: 'src/entry.rs', lines 344:0-364:1 -/
@[reducible]
def entry.fill_parts
  {H : Type _} {T3 : Type _} {Clause0_Account : Type _} {Clause0_Call : Type _}
  {Clause0_Rent : Type _} {Clause0_ReadGuard : Type _} {Clause0_WriteGuard :
  Type _} (RuntimeInst : entry.Runtime H Clause0_Account Clause0_Call
  Clause0_Rent Clause0_ReadGuard Clause0_WriteGuard) (HashPartsInst :
  entry.HashParts T3) (h : H) (parts : T3) (accounts : Slice Clause0_Account)
  (flags : Array Std.U8 61#usize) (metas : Slice Std.U8) :
  Result ((core.result.Result Std.Usize solana_program_error.ProgramError) ×
    T3)
  := do
  entry.fill_parts_loop RuntimeInst HashPartsInst h parts accounts flags metas
    0#usize 1#usize

/-- [basalt::entry::read_flags]: loop body 0:
    Source: 'src/entry.rs', lines 337:4-342:1 -/
@[rust_loop_body]
def entry.read_flags_loop.body
  (metas : Slice Std.U8) (count : Std.Usize) (flags : Array Std.U8 61#usize)
  (i : Std.Usize) :
  Result (ControlFlow ((Array Std.U8 61#usize) × Std.Usize)
    ((core.result.Result Unit solana_program_error.ProgramError) × (Array
    Std.U8 61#usize)))
  := do
  let i1 := Slice.len metas
  if i < i1
  then
    if i < basalt_core.MAX_CPI_ACCOUNTS
    then
      let i2 ← Slice.index_usize metas i
      let r ← basalt_core.meta i2 count
      let r1 ←
        core.result.Result.map_err
          P.Insts.CoreOpsFunctionFnOnceTupleRefusalProgramError r
          (entry.refuse)
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i3 ← basalt_core.meta_flags val
        let a ← Array.update flags i i3
        let i4 ← i + 1#usize
        ok (cont (a, i4))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame solana_program_error.ProgramError)
            residual
        ok (done (r2, flags))
    else ok (done (core.result.Result.Ok (), flags))
  else ok (done (core.result.Result.Ok (), flags))

/-- [basalt::entry::read_flags]: loop 0:
    Source: 'src/entry.rs', lines 337:4-342:1 -/
@[rust_loop]
def entry.read_flags_loop
  (flags : Array Std.U8 61#usize) (metas : Slice Std.U8) (count : Std.Usize)
  (i : Std.Usize) :
  Result ((core.result.Result Unit solana_program_error.ProgramError) × (Array
    Std.U8 61#usize))
  := do
  loop
    (fun (flags1, i1) => entry.read_flags_loop.body metas count flags1 i1)
    (flags, i)

/-- [basalt::entry::read_flags]:
    Source: 'src/entry.rs', lines 335:0-342:1 -/
@[reducible]
def entry.read_flags
  (flags : Array Std.U8 61#usize) (metas : Slice Std.U8) (count : Std.Usize) :
  Result ((core.result.Result Unit solana_program_error.ProgramError) × (Array
    Std.U8 61#usize))
  := do
  entry.read_flags_loop flags metas count 0#usize

/-- [basalt::entry::execute_signed]:
    Source: 'src/entry.rs', lines 368:0-389:1 -/
def entry.execute_signed
  {H : Type _} {Clause0_Account : Type _} {Clause0_Call : Type _} {Clause0_Rent
  : Type _} {Clause0_ReadGuard : Type _} {Clause0_WriteGuard : Type _}
  (RuntimeInst : entry.Runtime H Clause0_Account Clause0_Call Clause0_Rent
  Clause0_ReadGuard Clause0_WriteGuard) (h : H) (receipt : Clause0_Account)
  (key : Array Std.U8 32#usize) (header : Slice Std.U8)
  (accounts : Slice Clause0_Account) (metas : Slice Std.U8)
  (data : Slice Std.U8) :
  Result ((core.result.Result Bool solana_program_error.ProgramError) × H)
  := do
  let flags := Array.repeat 61#usize 0#u8
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let parts := Array.repeat 124#usize s
  let i := Slice.len accounts
  let (r, flags1) ← entry.read_flags flags metas i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let parts1 ← Array.update parts 0#usize header
    let (r1, parts2) ←
      entry.fill_parts RuntimeInst
        ArraySharedPSliceU8124.Insts.BasaltEntryHashParts h parts1 accounts
        flags1 metas
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let parts3 ← Array.update parts2 val data
      let s1 ← lift (Array.to_slice parts3)
      let i1 ← val + 1#usize
      let o ←
        core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice
          (Slice Std.U8)) s1 { «end» := i1 }
      let r2 ←
        core.option.Option.ok_or o
          solana_program_error.ProgramError.InvalidArgument
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        entry.signed RuntimeInst h receipt key val1
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Bool (core.convert.FromSame solana_program_error.ProgramError)
            residual
        ok (r3, h)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Bool (core.convert.FromSame solana_program_error.ProgramError)
          residual
      ok (r2, h)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        Bool (core.convert.FromSame solana_program_error.ProgramError) residual
    ok (r1, h)

/-- [basalt::entry::execute::MALFORMED]
    Source: 'src/entry.rs', lines 289:4-289:73 -/
@[global_simps, irreducible]
def entry.execute.MALFORMED : solana_program_error.ProgramError :=
  solana_program_error.ProgramError.InvalidInstructionData

/-- [basalt::entry::execute]:
    Source: 'src/entry.rs', lines 281:0-333:1 -/
def entry.execute
  {H : Type _} {Clause0_Account : Type _} {Clause0_Call : Type _} {Clause0_Rent
  : Type _} {Clause0_ReadGuard : Type _} {Clause0_WriteGuard : Type _}
  (RuntimeInst : entry.Runtime H Clause0_Account Clause0_Call Clause0_Rent
  Clause0_ReadGuard Clause0_WriteGuard) (h : H) (vault : Clause0_Account)
  (receipt : Clause0_Account) (target : Clause0_Account)
  (accounts : Slice Clause0_Account) (fields : Slice Std.U8) :
  Result ((core.result.Result Unit solana_program_error.ProgramError) × H)
  := do
  let i := Slice.len fields
  if i < 17#usize
  then ok (core.result.Result.Err entry.execute.MALFORMED, h)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) fields
        { «end» := 8#usize }
    let r ← entry.word s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) fields
          { start := 8#usize, «end» := 16#usize }
      let r1 ← entry.word s1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let count ← Slice.index_usize fields 16#usize
        let rest ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) fields
            { start := 17#usize }
        let i1 ← lift (core.convert.num.FromUsizeU8.from count)
        if i1 > basalt_core.MAX_CPI_ACCOUNTS
        then ok (core.result.Result.Err entry.execute.MALFORMED, h)
        else
          let i2 ← lift (core.convert.num.FromUsizeU8.from count)
          let i3 := Slice.len rest
          if i2 > i3
          then ok (core.result.Result.Err entry.execute.MALFORMED, h)
          else
            let i4 ← lift (core.convert.num.FromUsizeU8.from count)
            let (metas, data) ← core.slice.Slice.split_at rest i4
            let b ← basalt_core.uniform metas
            if b
            then
              let b1 ← RuntimeInst.writable h vault
              if b1
              then
                let b2 ← RuntimeInst.executable h target
                if b2
                then
                  let a ← RuntimeInst.address h target
                  let a1 ← RuntimeInst.program_id h
                  let b3 ←
                    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8
                      a a1
                  if b3
                  then
                    ok (core.result.Result.Err
                      solana_program_error.ProgramError.IncorrectProgramId, h)
                  else
                    let (r2, h1) ← entry.load RuntimeInst h vault
                    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                    match cf2 with
                    | core.ops.control_flow.ControlFlow.Continue val2 =>
                      let s2 ← entry.Loaded.scope RuntimeInst val2 h1 vault
                      let a2 ← RuntimeInst.address h1 target
                      let header ←
                        basalt_core.execute_header s2 val val1 a2 count
                      let s3 ← lift (Array.to_slice header)
                      let (r3, h2) ←
                        entry.execute_signed RuntimeInst h1 receipt val2.key s3
                          accounts metas data
                      let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                      match cf3 with
                      | core.ops.control_flow.ControlFlow.Continue val3 =>
                        let r4 ← RuntimeInst.clock h2
                        let cf4 ←
                          core.result.Result.Insts.CoreOpsTry.branch r4
                        match cf4 with
                        | core.ops.control_flow.ControlFlow.Continue val4 =>
                          let r5 ←
                            basalt_core.execute val2.vault val val1 val4 val3
                          let r6 ←
                            core.result.Result.map_err
                              P.Insts.CoreOpsFunctionFnOnceTupleRefusalProgramError
                              r5 (entry.refuse)
                          let cf5 ←
                            core.result.Result.Insts.CoreOpsTry.branch r6
                          match cf5 with
                          | core.ops.control_flow.ControlFlow.Continue val5 =>
                            let (r7, h3) ←
                              entry.store RuntimeInst h2 vault val5
                            let cf6 ←
                              core.result.Result.Insts.CoreOpsTry.branch r7
                            match cf6 with
                            | core.ops.control_flow.ControlFlow.Continue _ =>
                              let before ← RuntimeInst.lamports h3 vault
                              let s4 ← lift (Array.to_slice val2.domain)
                              let s5 ← lift (Array.to_slice val2.key)
                              let s6 ← lift (Array.to_slice val2.bump)
                              let (r8, h4) ←
                                entry.call RuntimeInst h3 target accounts metas
                                  data
                                  (Array.make 4#usize [
                                    entry.SEED, s4, s5, s6
                                    ])
                              let cf7 ←
                                core.result.Result.Insts.CoreOpsTry.branch r8
                              match cf7 with
                              | core.ops.control_flow.ControlFlow.Continue _ =>
                                let i5 ← RuntimeInst.lamports h4 vault
                                let r9 ← basalt_core.held before i5
                                let r10 ←
                                  core.result.Result.map_err
                                    P.Insts.CoreOpsFunctionFnOnceTupleRefusalProgramError
                                    r9 (entry.refuse)
                                ok (r10, h4)
                              | core.ops.control_flow.ControlFlow.Break
                                residual =>
                                let r9 ←
                                  from_residual
                                    Unit (core.convert.FromSame
                                    solana_program_error.ProgramError) residual
                                ok (r9, h4)
                            | core.ops.control_flow.ControlFlow.Break residual
                              =>
                              let r8 ←
                                from_residual
                                  Unit (core.convert.FromSame
                                  solana_program_error.ProgramError) residual
                              ok (r8, h3)
                          | core.ops.control_flow.ControlFlow.Break residual =>
                            let r7 ←
                              from_residual
                                Unit (core.convert.FromSame
                                solana_program_error.ProgramError) residual
                            ok (r7, h2)
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          let r5 ←
                            from_residual
                              Unit (core.convert.FromSame
                              solana_program_error.ProgramError) residual
                          ok (r5, h2)
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r4 ←
                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                            Unit (core.convert.FromSame
                            solana_program_error.ProgramError) residual
                        ok (r4, h2)
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r3 ←
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                          Unit (core.convert.FromSame
                          solana_program_error.ProgramError) residual
                      ok (r3, h1)
                else
                  ok (core.result.Result.Err
                    solana_program_error.ProgramError.IncorrectProgramId, h)
              else
                ok (core.result.Result.Err
                  solana_program_error.ProgramError.InvalidArgument, h)
            else
              ok (core.result.Result.Err
                solana_program_error.ProgramError.InvalidArgument, h)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame solana_program_error.ProgramError)
            residual
        ok (r2, h)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame solana_program_error.ProgramError)
          residual
      ok (r1, h)

/-- [basalt::entry::withdraw]:
    Source: 'src/entry.rs', lines 244:0-279:1 -/
def entry.withdraw
  {H : Type _} {Clause0_Account : Type _} {Clause0_Call : Type _} {Clause0_Rent
  : Type _} {Clause0_ReadGuard : Type _} {Clause0_WriteGuard : Type _}
  (RuntimeInst : entry.Runtime H Clause0_Account Clause0_Call Clause0_Rent
  Clause0_ReadGuard Clause0_WriteGuard) (h : H) (vault : Clause0_Account)
  (recipient : Clause0_Account) (receipt : Clause0_Account)
  (fields : Slice Std.U8) :
  Result ((core.result.Result Unit solana_program_error.ProgramError) × H)
  := do
  let i := Slice.len fields
  if i != 24#usize
  then
    ok (core.result.Result.Err
      solana_program_error.ProgramError.InvalidInstructionData, h)
  else
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) fields
        { «end» := 8#usize }
    let r ← entry.word s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) fields
          { start := 8#usize, «end» := 16#usize }
      let r1 ← entry.word s1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) fields
            { start := 16#usize }
        let r2 ← entry.word s2
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let r3 ← entry.payee RuntimeInst h vault recipient
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (r4, h1) ← entry.load RuntimeInst h vault
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let s3 ← entry.Loaded.scope RuntimeInst val3 h1 vault
              let a ← RuntimeInst.address h1 recipient
              let message ← basalt_core.withdraw_message s3 a val val1 val2
              let i1 ← RuntimeInst.lamports h1 recipient
              let r5 ← RuntimeInst.rent h1
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val4 =>
                let i2 ← RuntimeInst.data_len h1 vault
                let r6 ← RuntimeInst.minimum h1 val4 i2
                let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue val5 =>
                  let s4 ← lift (Array.to_slice message)
                  let s5 ← lift (Array.to_slice (Array.make 1#usize [ s4 ]))
                  let (r7, h2) ←
                    entry.signed RuntimeInst h1 receipt val3.key s5
                  let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                  match cf7 with
                  | core.ops.control_flow.ControlFlow.Continue val6 =>
                    let r8 ← RuntimeInst.clock h2
                    let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
                    match cf8 with
                    | core.ops.control_flow.ControlFlow.Continue val7 =>
                      let r9 ←
                        basalt_core.withdraw val3.vault
                          {
                            amount := val,
                            nonce := val1,
                            recipient_lamports := i1,
                            rent_floor := val5
                          } val2 val7 val6
                      let r10 ←
                        core.result.Result.map_err
                          P.Insts.CoreOpsFunctionFnOnceTupleRefusalProgramError
                          r9 (entry.refuse)
                      let cf9 ←
                        core.result.Result.Insts.CoreOpsTry.branch r10
                      match cf9 with
                      | core.ops.control_flow.ControlFlow.Continue val8 =>
                        let (r11, h3) ←
                          entry.store RuntimeInst h2 vault val8.vault
                        let cf10 ←
                          core.result.Result.Insts.CoreOpsTry.branch r11
                        match cf10 with
                        | core.ops.control_flow.ControlFlow.Continue _ =>
                          let h4 ←
                            RuntimeInst.set_lamports h3 vault
                              val8.vault.lamports
                          let h5 ←
                            RuntimeInst.set_lamports h4 recipient
                              val8.recipient_lamports
                          ok (core.result.Result.Ok (), h5)
                        | core.ops.control_flow.ControlFlow.Break residual =>
                          let r12 ←
                            from_residual
                              Unit (core.convert.FromSame
                              solana_program_error.ProgramError) residual
                          ok (r12, h3)
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r11 ←
                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                            Unit (core.convert.FromSame
                            solana_program_error.ProgramError) residual
                        ok (r11, h2)
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r9 ←
                        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                          Unit (core.convert.FromSame
                          solana_program_error.ProgramError) residual
                      ok (r9, h2)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r8 ←
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        Unit (core.convert.FromSame
                        solana_program_error.ProgramError) residual
                    ok (r8, h2)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r7 ←
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      Unit (core.convert.FromSame
                      solana_program_error.ProgramError) residual
                  ok (r7, h1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r6 ←
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    Unit (core.convert.FromSame
                    solana_program_error.ProgramError) residual
                ok (r6, h1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r5 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame
                  solana_program_error.ProgramError) residual
              ok (r5, h1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame solana_program_error.ProgramError)
                residual
            ok (r4, h)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame solana_program_error.ProgramError)
              residual
          ok (r3, h)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame solana_program_error.ProgramError)
            residual
        ok (r2, h)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame solana_program_error.ProgramError)
          residual
      ok (r1, h)

/-- [basalt::entry::dispatch]:
    Source: 'src/entry.rs', lines 112:0-140:1 -/
def entry.dispatch
  {H : Type _} {Clause0_Account : Type _} {Clause0_Call : Type _} {Clause0_Rent
  : Type _} {Clause0_ReadGuard : Type _} {Clause0_WriteGuard : Type _}
  (RuntimeInst : entry.Runtime H Clause0_Account Clause0_Call Clause0_Rent
  Clause0_ReadGuard Clause0_WriteGuard) (h : H)
  (accounts : Slice Clause0_Account) (data : Slice Std.U8) :
  Result ((core.result.Result Unit solana_program_error.ProgramError) × H)
  := do
  let b ← core.slice.Slice.is_empty data
  if b
  then
    ok (core.result.Result.Err
      solana_program_error.ProgramError.InvalidInstructionData, h)
  else
    let fields ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) data
        { start := 1#usize }
    let i ← Slice.index_usize data 0#usize
    let i1 := Slice.len accounts
    match i with
    | 0#uscalar =>
      match i1.val with
      | 3 =>
        let t ← Slice.index_usize accounts 0#usize
        let t1 ← Slice.index_usize accounts 1#usize
        let t2 ← Slice.index_usize accounts 2#usize
        entry.initialize RuntimeInst h t t1 t2 fields
      | _ =>
        if 0#u8 <= i
        then
          if i <= 7#u8
          then
            ok (core.result.Result.Err
              solana_program_error.ProgramError.InvalidArgument, h)
          else
            ok (core.result.Result.Err
              solana_program_error.ProgramError.InvalidInstructionData, h)
        else
          ok (core.result.Result.Err
            solana_program_error.ProgramError.InvalidInstructionData, h)
    | 1#uscalar =>
      match i1.val with
      | 3 =>
        let t ← Slice.index_usize accounts 0#usize
        let t1 ← Slice.index_usize accounts 1#usize
        let t2 ← Slice.index_usize accounts 2#usize
        entry.withdraw RuntimeInst h t t1 t2 fields
      | _ =>
        if 0#u8 <= i
        then
          if i <= 7#u8
          then
            ok (core.result.Result.Err
              solana_program_error.ProgramError.InvalidArgument, h)
          else
            ok (core.result.Result.Err
              solana_program_error.ProgramError.InvalidInstructionData, h)
        else
          ok (core.result.Result.Err
            solana_program_error.ProgramError.InvalidInstructionData, h)
    | 2#uscalar =>
      match i1.val with
      | 2 =>
        let t ← Slice.index_usize accounts 0#usize
        let t1 ← Slice.index_usize accounts 1#usize
        entry.authorize RuntimeInst h t t1 fields
      | _ =>
        if 0#u8 <= i
        then
          if i <= 7#u8
          then
            ok (core.result.Result.Err
              solana_program_error.ProgramError.InvalidArgument, h)
          else
            ok (core.result.Result.Err
              solana_program_error.ProgramError.InvalidInstructionData, h)
        else
          ok (core.result.Result.Err
            solana_program_error.ProgramError.InvalidInstructionData, h)
    | 3#uscalar =>
      match i1.val with
      | 2 =>
        let t ← Slice.index_usize accounts 0#usize
        let t1 ← Slice.index_usize accounts 1#usize
        entry.claim RuntimeInst h t t1 fields
      | _ =>
        if 0#u8 <= i
        then
          if i <= 7#u8
          then
            ok (core.result.Result.Err
              solana_program_error.ProgramError.InvalidArgument, h)
          else
            ok (core.result.Result.Err
              solana_program_error.ProgramError.InvalidInstructionData, h)
        else
          ok (core.result.Result.Err
            solana_program_error.ProgramError.InvalidInstructionData, h)
    | 4#uscalar =>
      if 3#usize <= i1
      then
        let t ← Slice.index_usize accounts 0#usize
        let t1 ← Slice.index_usize accounts 1#usize
        let t2 ← Slice.index_usize accounts 2#usize
        entry.execute RuntimeInst h t t1 t2 accounts fields
      else
        if 0#u8 <= i
        then
          if i <= 7#u8
          then
            ok (core.result.Result.Err
              solana_program_error.ProgramError.InvalidArgument, h)
          else
            ok (core.result.Result.Err
              solana_program_error.ProgramError.InvalidInstructionData, h)
        else
          ok (core.result.Result.Err
            solana_program_error.ProgramError.InvalidInstructionData, h)
    | 5#uscalar =>
      match i1.val with
      | 2 =>
        let t ← Slice.index_usize accounts 0#usize
        let t1 ← Slice.index_usize accounts 1#usize
        entry.begin RuntimeInst h t t1 fields
      | _ =>
        if 0#u8 <= i
        then
          if i <= 7#u8
          then
            ok (core.result.Result.Err
              solana_program_error.ProgramError.InvalidArgument, h)
          else
            ok (core.result.Result.Err
              solana_program_error.ProgramError.InvalidInstructionData, h)
        else
          ok (core.result.Result.Err
            solana_program_error.ProgramError.InvalidInstructionData, h)
    | 6#uscalar =>
      match i1.val with
      | 2 =>
        let t ← Slice.index_usize accounts 0#usize
        let t1 ← Slice.index_usize accounts 1#usize
        entry.advance RuntimeInst h t t1 fields
      | _ =>
        if 0#u8 <= i
        then
          if i <= 7#u8
          then
            ok (core.result.Result.Err
              solana_program_error.ProgramError.InvalidArgument, h)
          else
            ok (core.result.Result.Err
              solana_program_error.ProgramError.InvalidInstructionData, h)
        else
          ok (core.result.Result.Err
            solana_program_error.ProgramError.InvalidInstructionData, h)
    | 7#uscalar =>
      match i1.val with
      | 2 =>
        let t ← Slice.index_usize accounts 0#usize
        let t1 ← Slice.index_usize accounts 1#usize
        entry.close RuntimeInst h t t1 fields
      | _ =>
        if 0#u8 <= i
        then
          if i <= 7#u8
          then
            ok (core.result.Result.Err
              solana_program_error.ProgramError.InvalidArgument, h)
          else
            ok (core.result.Result.Err
              solana_program_error.ProgramError.InvalidInstructionData, h)
        else
          ok (core.result.Result.Err
            solana_program_error.ProgramError.InvalidInstructionData, h)
    | _ =>
      if 0#u8 <= i
      then
        if i <= 7#u8
        then
          ok (core.result.Result.Err
            solana_program_error.ProgramError.InvalidArgument, h)
        else
          ok (core.result.Result.Err
            solana_program_error.ProgramError.InvalidInstructionData, h)
      else
        ok (core.result.Result.Err
          solana_program_error.ProgramError.InvalidInstructionData, h)

/-- [basalt::entry::fault]:
    Source: 'src/entry.rs', lines 563:0-569:1 -/
def entry.fault
  (fault : basalt_slh.receipt.Fault) :
  Result solana_program_error.ProgramError
  := do
  match fault with
  | basalt_slh.receipt.Fault.State =>
    ok solana_program_error.ProgramError.InvalidAccountData
  | basalt_slh.receipt.Fault.Input =>
    ok solana_program_error.ProgramError.InvalidInstructionData
  | basalt_slh.receipt.Fault.Signature =>
    ok (solana_program_error.ProgramError.Custom entry.INVALID_SIGNATURE)

end basalt
