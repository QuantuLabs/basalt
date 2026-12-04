/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

/-! # Owned declaration axiom checks

Defines the command that checks declarations in selected owned modules and their transitive
axioms, rejects axiom and opaque declarations, and reports module coverage. Only propositional
extensionality, classical choice and quotient soundness are admitted as dependencies.
-/

open Lean Elab Command in
elab "audit_owned " mods:str : command => do
  let env := (← getEnv).setExporting false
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
      let axs ← Lean.collectAxioms decl
      for ax in axs do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{decl} depends on untrusted assumption {ax}"
      logInfo m!"AUDIT {owner} {decl}: {axs}"
  for i in [:wanted.length] do
    if counts[i]! == 0 then throwError "no declarations audited for {wanted[i]!}"
    logInfo m!"COVERED {wanted[i]!}: {counts[i]!} declarations"
