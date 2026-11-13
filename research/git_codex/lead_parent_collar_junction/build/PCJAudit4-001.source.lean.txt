import PCJJunctionSmall4
import PCJJunctionUniform3
import PCJExactTypes2
import Lean

noncomputable section ExactTypes
open Poincare4D.ParentCollarLead Poincare4D.ThreeStageSmoothAtlas Set Metric Topology
open scoped ContDiff
example (negative : Bool) {ρ : ℝ} (hρ : ρ < 1 / 16) :
    ∃ η c p : ℝ, 0 < η ∧ η ≤ 1 / 32 ∧ 0 < c ∧ 0 < p ∧ p ≤ 1 ∧
      ∀ j : Bool, ∀ (δ : ℝ) (lam : ℝ → ℝ) (L κ : ℝ), 0 < δ → δ < ρ →
        IsProfile lam δ L κ → L ≤ c → κ ≤ c * η →
        ContDiffOn ℝ ∞ (jPolarR2 negative j lam η) (jBoxR2 j δ ρ η) ∧
        ∀ q ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im ≤ 0}, ∀ v,
          p / 16 * nsq v ≤ jPair p j (fderiv ℝ (jPolarR2 negative j lam η) q v) v :=
  pcj_actual_uniform_packet3 negative hρ
example (negative : Bool) {ρ : ℝ} (hρ : ρ < 1 / 16) (η₁ : ℝ) (hη₁ : 0 < η₁) :
    ∃ η c p : ℝ, 0 < η ∧ η ≤ η₁ ∧ η ≤ 1 / 32 ∧ 0 < c ∧ 0 < p ∧ p ≤ 1 ∧
      ∀ j : Bool, ∀ (δ : ℝ) (lam : ℝ → ℝ) (L κ : ℝ), 0 < δ → δ < ρ →
        IsProfile lam δ L κ → L ≤ c → κ ≤ c * η →
        ContDiffOn ℝ ∞ (jPolarR2 negative j lam η) (jBoxR2 j δ ρ η) ∧
        ∀ q ∈ jBoxR2 j δ ρ η ∩ {q | q.1.im ≤ 0}, ∀ v,
          p / 16 * nsq v ≤ jPair p j (fderiv ℝ (jPolarR2 negative j lam η) q v) v :=
  pcj_actual_uniform_packet4 negative hρ η₁ hη₁
example : junctionSmallTarget := junctionSmallTarget_holds
example : junctionUniformTarget := junctionUniformTarget_holds'
example : junctionUniformTarget := junctionUniformTarget_holds
example : pcollA3JunctionTargetR2 := pcollA3JunctionTargetR2_holds
-- Frozen identity: j is INSIDE the common existential.
example : junctionUniformTarget =
  (∀ (negative : Bool) (ρ : ℝ), ρ < 1 / 16 → ∃ η₀ c : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 32 ∧ 0 < c ∧
    ∀ j : Bool, ∀ (δ : ℝ) (lam : ℝ → ℝ) (L κ : ℝ), 0 < δ → δ < ρ → IsProfile lam δ L κ → L ≤ c → κ ≤ c * η₀ →
      ContDiffOn ℝ ∞ (jPolarR2 negative j lam η₀) (jBoxR2 j δ ρ η₀) ∧
      InjOn (jPolarR2 negative j lam η₀) (jBoxR2 j δ ρ η₀ ∩ {q | q.1.im ≤ 0}) ∧
      (∀ q ∈ jBoxR2 j δ ρ η₀ ∩ {q | q.1.im ≤ 0}, (fderiv ℝ (jPolarR2 negative j lam η₀) q).IsInvertible) ∧
      IsOpen (jPolarR2 negative j lam η₀ '' (jBoxR2 j δ ρ η₀ ∩ {q | q.1.im < 0}))) := rfl
-- Frozen identity: arbitrary eta1 precedes the common existential, and eta0<=eta1.
example : junctionSmallTarget =
  (∀ (negative : Bool) (ρ : ℝ), ρ < 1 / 16 → ∀ η₁ : ℝ, 0 < η₁ → ∃ η₀ c : ℝ,
    0 < η₀ ∧ η₀ ≤ η₁ ∧ η₀ ≤ 1 / 32 ∧ 0 < c ∧
    ∀ j : Bool, ∀ (δ : ℝ) (lam : ℝ → ℝ) (L κ : ℝ), 0 < δ → δ < ρ → IsProfile lam δ L κ → L ≤ c → κ ≤ c * η₀ →
      ContDiffOn ℝ ∞ (jPolarR2 negative j lam η₀) (jBoxR2 j δ ρ η₀) ∧
      InjOn (jPolarR2 negative j lam η₀) (jBoxR2 j δ ρ η₀ ∩ {q | q.1.im ≤ 0}) ∧
      (∀ q ∈ jBoxR2 j δ ρ η₀ ∩ {q | q.1.im ≤ 0}, (fderiv ℝ (jPolarR2 negative j lam η₀) q).IsInvertible) ∧
      IsOpen (jPolarR2 negative j lam η₀ '' (jBoxR2 j δ ρ η₀ ∩ {q | q.1.im < 0}))) := rfl
end ExactTypes

open Lean Elab Command
run_cmd do
  let check ← liftIO <| IO.Process.output {
    cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", "/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_parent_collar_junction/EVIDENCE4.sha256"], cwd := some "/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_parent_collar_junction" }
  unless check.exitCode == 0 do throwError "SOURCE_RECEIPT_SUPPLIER_BINDING_FAILURE"
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`PCJConsequences, `PCJCutoff, `PCJCutoffBounds, `PCJDepthControl2, `PCJDepthDeriv, `PCJDeriv, `PCJDomain, `PCJExactTypes, `PCJExactTypes2, `PCJIntegration2, `PCJJointTaylor2, `PCJJunctionUniform3, `PCJLocalJet2, `PCJLocalSlice2, `PCJLocalSubstitution2, `PCJLocalUniform2, `PCJLowerBounds, `PCJLowerDisk, `PCJModel, `PCJModelPair, `PCJRegBounds, `PCJSmooth, `PCJStripBounds2, `PCJStripModel2, `PCJTransfer3, `PCJWeight2, `PCJSmall4, `PCJJunctionSmall4]
  let checkOnly : Array Name := #[`PCJExactTypes, `PCJExactTypes2]
  let frozenModules : Array Name := #[`PCA2JunctionUniform, `PCA2JunctionSmall]
  let mut owned : Array Name := #[]
  let mut frozen : Array Name := #[]
  for m in modules ++ frozenModules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let names := env.header.moduleData[i]!.constNames
        if names.isEmpty then
          unless checkOnly.contains m do throwError "EMPTY_OWNED_MODULE {m}"
          logInfo m!"CHECK_ONLY_EMPTY_MODULE {m}"
        if frozenModules.contains m then frozen := frozen ++ names else owned := owned ++ names
    unless found do throwError "MISSING_MODULE {m}"
  let claims : Array (Name × Name) := #[
    (`Poincare4D.ParentCollarLead.junctionSmallTarget, `Poincare4D.ParentCollarLead.junctionSmallTarget_holds),
    (`Poincare4D.ParentCollarLead.junctionUniformTarget, `Poincare4D.ParentCollarLead.junctionUniformTarget_holds'),
    (`Poincare4D.ParentCollarLead.junctionUniformTarget, `Poincare4D.ParentCollarLead.junctionUniformTarget_holds),
    (`Poincare4D.ParentCollarLead.pcollA3JunctionTargetR2, `Poincare4D.ParentCollarLead.pcollA3JunctionTargetR2_holds)]
  for (target, proofName) in claims do
    let some ti := env.find? target | throwError "UNKNOWN_FROZEN_TARGET {target}"
    match ti with
    | .defnInfo _ => pure ()
    | _ => throwError "FROZEN_TARGET_CHANGED_KIND {target}"
    unless owned.contains proofName do throwError "CLAIM_NOT_OWNED {proofName}"
    let some pi := env.find? proofName | throwError "UNKNOWN_CLAIM {proofName}"
    unless pi.isTheorem do throwError "CLAIM_NOT_THEOREM {proofName}"
    unless pi.type == mkConst target do throwError "CLAIM_NOT_EXACT_FROZEN_TYPE {proofName}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut theorems : Nat := 0
  for n in owned ++ frozen do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED_OR_FROZEN_CONSTANT {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "DISALLOWED_OWNED_OR_FROZEN_DECLARATION {n}"
    if ci.isTheorem then theorems := theorems + 1
  let mut pending : Array Name := owned ++ frozen
  let mut seen : Std.HashSet Name := {}
  let mut ax : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "UNKNOWN_CONSTANT_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then throwError "UNSAFE_PARTIAL_CLOSURE_CONSTANT {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "NONSTANDARD_CLOSURE_AXIOM {n}"
        ax := ax.push n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
      | _ => pure ()
  unless ax.size == 3 do throwError "EXPECTED_EXACTLY_STD3 {ax}"
  logInfo m!"PCJ_AUDIT4_PASS modules={modules.size} owned={owned.size} frozen={frozen.size} theorems={theorems} closure={seen.size} axioms={ax}"
  logInfo "EXACT_FROZEN_SMALL_JUNCTION_PROVED; UNIFORM_CONSISTENCY_COROLLARY_PROVED; ORIGINAL_POINCARE_INCOMPLETE"
