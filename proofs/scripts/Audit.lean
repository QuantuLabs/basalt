/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

/-! # Owned declaration checks

Defines the command that checks declarations in selected owned modules and their transitive
assumptions, executable attributes and module coverage. Only propositional
extensionality, classical choice and quotient soundness are admitted as dependencies.
-/

open Lean Elab Command in
elab "audit_owned " mods:str : command => do
  let env := (← getEnv).setExporting false
  let ctorIndexPair := fun (src impl : Name) =>
    match env.find? src.getPrefix with
    | some (.inductInfo ind) =>
      ind.numCtors > 1 && src == ind.name.str "ctorIdx" && impl == src.str "_impl" &&
        ((env.find? impl).bind (·.value?)).any fun value =>
          let body := value.getLambdaBody
          body.isAppOfArity ``getObjTagNat 2 && body.appArg! == .bvar 0
    | _ => false
  let wanted := (mods.getString.splitOn " " |>.map String.toName) ++ [env.mainModule]
  let mut counts : Array Nat := Array.replicate wanted.length 0
  for entry in env.constants.toList do
    let decl := entry.1
    let ci := entry.2
    let owner := ((env.getModuleIdxFor? decl).map fun idx => env.header.moduleNames[idx.toNat]!).getD env.mainModule
    let chosen := wanted.contains owner
    if chosen then
      let idx := wanted.toArray.idxOf owner
      counts := counts.modify idx (· + 1)
      match ci with
      | .axiomInfo _ => throwError "untrusted assumption declaration: {decl}"
      | .opaqueInfo _ => throwError "blocked declaration kind: {decl}"
      | _ => pure ()
      if ci.isUnsafe then
        let src := decl.getPrefix
        unless ctorIndexPair src decl && Lean.Compiler.getImplementedBy? env src == some decl do
          throwError "blocked declaration safety: {decl}"
      if let some impl := Lean.Compiler.getImplementedBy? env decl then
        unless ctorIndexPair decl impl do
          throwError "blocked implementation override: {decl}"
      if Lean.isExtern env decl then
        throwError "blocked foreign implementation: {decl}"
      let axs ← Lean.withEnv env (Lean.collectAxioms decl)
      for ax in axs do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{decl} depends on untrusted assumption {ax}"
      logInfo m!"AUDIT {owner} {decl}: {axs}"
  for i in [:wanted.length] do
    if counts[i]! == 0 then throwError "no declarations audited for {wanted[i]!}"
    logInfo m!"COVERED {wanted[i]!}: {counts[i]!} declarations"
