import PCA2Profile
import PCA2Formula
import PCA2Width
import PCA2Junction
import PCA2Transition
import PCA2JunctionUniform
import PCA2Coords2
import PCA2UniformData
import PCA2Separation
import PCA2Embedding
import PCA2Smooth
import PCA2Main
import Lean

/-! Throwing cumulative proof audit. Excluded original Candidate and Coords are not imported.
PCA2Candidate is explicitly unbuilt after three failed attempts.
This audit makes no assertion of A2 or of the original Poincare theorem. -/
open Lean Elab Command in
run_cmd do
  let root := "/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_parent_collar_a2/"
  let check ← liftIO <| IO.Process.output {
    cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", root ++ "INPUTS.sha256", root ++ "CONTINUATION_INPUTS.sha256", root ++ "STATEMENT_FREEZE_A2.sha256"] }
  unless check.exitCode == 0 do throwError "Frozen inputs changed: {check.stdout} {check.stderr}"
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`PCA2Profile, `PCA2Formula, `PCA2Width, `PCA2Junction, `PCA2Transition, `PCA2JunctionUniform, `PCA2Coords2, `PCA2UniformData, `PCA2Separation, `PCA2Embedding, `PCA2Smooth, `PCA2Main]
  let mut owned : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let names := env.header.moduleData[i]!.constNames
        if names.isEmpty then throwError "Empty owned module {m}"
        owned := owned ++ names
    unless found do throwError "Missing owned module {m}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut theorems : Nat := 0
  for n in owned do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED_CONSTANT {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Disallowed owned declaration {n}"
    if ci.isTheorem then theorems := theorems + 1
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "UNKNOWN_CONSTANT_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Unsafe/partial closure constant {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Nonstandard closure axiom {n}"
        axioms := axioms.push n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
      | _ => pure ()
  unless axioms.size == 3 do throwError "Expected exactly three standard axioms, found {axioms}"
  logInfo m!"PCA2MainAudit_PARTIAL_PASS modules={modules.size} owned={owned.size} theorems={theorems} closure={seen.size} axioms={axioms}"

noncomputable section
set_option autoImplicit false
open Poincare4D.ParentCollarLead

/-- Exact statement of the conditional analytic preparation, not a collar-existence claim. -/
example (hJ : pcollA3JunctionTargetR2) (negative : Bool) (δ ρ ε₀ : ℝ)
    (hδ : 0 < δ) (hδρ : δ < ρ) (hρ : ρ < 1 / 16) (hε₀ : 0 < ε₀) :
    Nonempty (PCA2.JunctionPreparation negative δ ρ ε₀) :=
  PCA2.prepare_junctions hJ negative δ ρ ε₀ hδ hδρ hρ hε₀

example : pcollA2TargetR2 ↔
    ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ),
      Nonempty (ParentCollarR2 sign k N) := PCA2.target_iff_nonempty

-- This checks only the explicit conditional reduction, with both unproved inputs visible.
example (hJ : junctionUniformTarget) (hA : PCA2.UniformAssemblyAvailable) : pcollA2TargetR2 :=
  PCA2.pcollA2TargetR2_of_junctionUniform_and_assembly hJ hA

open Lean Elab Command in
run_cmd do
  if (← getEnv).contains `Poincare4D.ParentCollarLead.pcollA2TargetR2_of_junctionUniform then
    throwError "Update the partial audit: an exact target declaration is now present"
  logInfo "REQUESTED_ONE_HYPOTHESIS_A2_TARGET_UNPROVED"
