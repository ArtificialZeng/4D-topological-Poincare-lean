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
import PCA2JunctionSmall
import PCA2SmallData
import PCA2ConeControl
import PCA2ConeMem
import PCA2SmallChoice
import PCA2Boundary
import PCA2OffOuter
import PCA2OffTubes
import PCA2Inj
import PCA2Emb
import PCA2SmoothNeg
import PCA2MainS
import PCA2Certified
import PCA2AngleBounds
import PCA2InjAngles
import PCA2InjRegions
import PCA2InjMain
import PCA2EmbMain
import PCA2ReadoutDef
import PCA2ReadoutAgree
import PCA2ReadoutLeft
import PCA2ReadoutAngles
import PCA2ReadoutPieces
import PCA2ReadoutInj
import PCA2WindowLift
import PCA2EmbWindow
import PCA2MainS4
import PCA2ReadoutLocalRegion
import PCA2ReadoutOutside
import PCA2CutoffOrder
import PCA2ConeOrder
import PCA2ConeLocalTest
import PCA2OutsideCase9
import PCA2CoreCase9
import PCA2OutsideBox9
import PCA2NearOutside9
import PCA2RadialCase9
import PCA2CasesRemaining9
import PCA2InjFinal
import PCA2GammaPort10
import PCA2LocalBasePort10
import PCA2ConeBasePort10
import PCA2CoreOutside10
import PCA2ConeFar10
import PCA2CoreReduce10
import PCA2CoreBarrier10
import PCA2Noncore10
import PCA2InjFinal2
import Lean

/-! Throwing cumulative proof audit. Excluded original Candidate and Coords are not imported.
PCA2Candidate is explicitly unbuilt after three failed attempts.
This audit makes no assertion of A2 or of the original Poincare theorem. -/
open Lean Elab Command in
run_cmd do
  let root := "/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_parent_collar_a2/"
  let check ← liftIO <| IO.Process.output {
    cmd := "/usr/bin/shasum", args := #["-a", "256", "-c", root ++ "INPUTS.sha256", root ++ "CONTINUATION_INPUTS.sha256", root ++ "STATEMENT_FREEZE_A2.sha256", root ++ "STATEMENT_FREEZE_A2S.sha256", root ++ "FROZEN_INPUTS4.sha256", root ++ "FROZEN_INPUTS5.sha256", root ++ "FROZEN_INPUTS6.sha256", root ++ "FROZEN_INPUTS8.sha256", root ++ "FROZEN_INPUTS9.sha256", root ++ "FROZEN_INPUTS10.sha256"] }
  unless check.exitCode == 0 do throwError "Frozen inputs changed: {check.stdout} {check.stderr}"
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`PCA2Profile, `PCA2Formula, `PCA2Width, `PCA2Junction, `PCA2Transition, `PCA2JunctionUniform, `PCA2Coords2, `PCA2UniformData, `PCA2Separation, `PCA2Embedding, `PCA2Smooth, `PCA2JunctionSmall, `PCA2SmallData, `PCA2ConeControl, `PCA2ConeMem, `PCA2SmallChoice, `PCA2Boundary, `PCA2OffOuter, `PCA2OffTubes, `PCA2Inj, `PCA2Emb, `PCA2SmoothNeg, `PCA2MainS, `PCA2Certified, `PCA2AngleBounds, `PCA2InjAngles, `PCA2InjRegions, `PCA2InjMain, `PCA2EmbMain, `PCA2ReadoutDef, `PCA2ReadoutAgree, `PCA2ReadoutLeft, `PCA2ReadoutAngles, `PCA2ReadoutPieces, `PCA2ReadoutInj, `PCA2WindowLift, `PCA2EmbWindow, `PCA2MainS4, `PCA2ReadoutLocalRegion, `PCA2ReadoutOutside, `PCA2CutoffOrder, `PCA2ConeOrder, `PCA2ConeLocalTest, `PCA2OutsideCase9, `PCA2CoreCase9, `PCA2OutsideBox9, `PCA2NearOutside9, `PCA2RadialCase9, `PCA2CasesRemaining9, `PCA2InjFinal, `PCA2GammaPort10, `PCA2LocalBasePort10, `PCA2ConeBasePort10, `PCA2CoreOutside10, `PCA2ConeFar10, `PCA2CoreReduce10, `PCA2CoreBarrier10, `PCA2Noncore10, `PCA2InjFinal2]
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
  if seen.contains `Poincare4D.ParentCollarLead.PCA2.UniformAssemblyAvailable then
    throwError "Forbidden superseded universal-preparation assembly assumption in proof closure"
  logInfo m!"PCA2Audit10_CORE_CONE_RESIDUAL_PASS modules={modules.size} owned={owned.size} theorems={theorems} closure={seen.size} axioms={axioms}"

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

-- Every additional hypothesis is visible and quantified only over actual chosenTube outputs.
example (hJ : junctionSmallTarget)
    (hT : PCA2.OffTubesAnnulusProduced hJ)
    (hI : PCA2.FundamentalInjectivityProduced hJ)
    (hE : PCA2.EmbProduced hJ)
    (hS : PCA2.SmoothNegProduced hJ) : pcollA2TargetR2 :=
  pcollA2TargetR2_of_junctionSmall hJ hT hI hE hS

open Lean Elab Command in
run_cmd logInfo "PRIOR_CASE_ASSEMBLY_AUDITED; LATEST_CORE_CONE_RESIDUAL_CHECKED_BELOW; HJ_ONLY_INJECTIVITY_UNPROVED"

-- The staged certified target is consumed verbatim, at the collar's own eta/profile.
example (hJ : junctionSmallTarget)
    (hT : PCA2.OffTubesAnnulusProduced hJ)
    (hI : PCA2.FundamentalInjectivityProduced hJ)
    (hE : PCA2.EmbProduced hJ)
    (hS : PCA2.SmoothNegProduced hJ) : pcollA2CertifiedTargetR2 :=
  pcollA2CertifiedTargetR2_of_junctionSmall hJ hT hI hE hS

-- This is a negative result about the requested readout, not a negative A2 result.
example {n : ℕ} {sign : Fin n → Bool} {k : Fin n}
    (C : PCA2.PieceParameters sign k) (N : ℕ) :
    ¬ ∃ R : Poincare4D.FiniteKinkPlumbing.Space sign → ℂ × ℂ,
      PCA2.ReadoutLaw C N R ∧ PCA2.WindowReadoutContinuous C N R :=
  PCA2.no_single_window_continuous_readout C N

-- The completed old WIP composite retains the unresolved inputs explicitly.
example (hJ : junctionSmallTarget)
    (hTI : PCA2.FundamentalInjectivityProduced hJ → PCA2.OffTubesAnnulusProduced hJ)
    (hI : PCA2.FundamentalInjectivityProduced hJ)
    (hE : PCA2.EmbProduced hJ) (hS : PCA2.SmoothNegProduced hJ) : pcollA2CertifiedTargetR2 :=
  pcollA2CertifiedTargetR2_of_inj_emb_smooth_and_offTubesReduction hJ hTI hI hE hS

-- Exact type of the new conditional assembly. No hJ-only producer is claimed.
example (hJ : junctionSmallTarget) (hR : PCA2.RemainingInjectionCases hJ) :
    PCA2.FundamentalInjectivityProduced hJ :=
  PCA2.fundamentalInjectivityProduced_of_remaining_cases hJ hR

-- Continuation 9: cone_far is proved; the remaining core/cone case is explicit.
example (hJ : junctionSmallTarget) (hγ : PCA2.OutsideGammaInjective)
    (hL : ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀),
      PCA2.ConeLocalRemainingCase (PCA2.chosenTube hJ sign k ε₀ hε₀) N)
    (hC : PCA2.CoreConeInteriorProduced hJ) : PCA2.FundamentalInjectivityProduced hJ :=
  PCA2.fundamentalInjectivityProduced_of_gamma_coneLocal_coreInterior hJ hγ hL hC

example (hJ : junctionSmallTarget) (hγ : PCA2.OutsideGammaInjective)
    (hL : ∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ) (ε₀ : ℝ) (hε₀ : 0 < ε₀),
      PCA2.ConeLocalRemainingCase (PCA2.chosenTube hJ sign k ε₀ hε₀) N) :
    PCA2.FundamentalInjectivityProduced hJ ↔ PCA2.CoreConeInteriorProduced hJ :=
  PCA2.fundamentalInjectivityProduced_iff_coreInterior hJ hγ hL

open Lean Elab Command in
run_cmd logInfo "CONE_FAR_PROVED; NONCORE_INJECTION_FROM_TWO_OUTSOURCED_INPUTS_PROVED; CORE_CONE_INTERIOR_STILL_OPEN; NO_UNCONDITIONAL_INJECTIVITY_OR_A2_CLAIM"
