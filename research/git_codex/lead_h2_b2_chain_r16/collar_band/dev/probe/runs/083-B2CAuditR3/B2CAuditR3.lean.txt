import B2CActiveCancellationR3
import B2CActivePairWindowR3
import B2CActiveProjectionR3
import B2CActiveStripBandR3
import B2CAmbientPairBandR3
import B2CBandCutoffGermR3
import B2CBandFlowR3
import B2CBandedMovesR3
import B2CBandedOrderR3
import B2CBandedSplitR3
import B2CBoundaryWindowBackgroundR3
import B2CCancellationBandR3
import B2CClearWindowOrderingR3
import B2CCompactWindowBackgroundR3
import B2CCompactWindowCutoffR3
import B2CCompactWindowStripR3
import B2CExcludedTrajectoryCutoffR3
import B2CFiniteWindowR3
import B2CNormalizeReferenceR3
import B2CProductAmbientPairR3
import B2CProductBandCounterexamplesR3
import B2CProductBandGeometry
import B2CProductOrderingR3
import B2CProtectedBandCorrectedR3
import B2CReadyActiveCutoffR3
import B2CReferenceAmbientBandR3
import B2CReferenceRegularEndsR3
import B2CRegularEndsPairBandR3
import B2CStateOrbitBandR3
import B2CStatementsR3
import B2CStripBoundaryObstructionR3
import B2CDualBandR3
import B2COriginalOrderingObstructionR3
import Lean

set_option autoImplicit false
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

example : B2S1R3 (productCollarBandR3 (1/8) le_rfl (by norm_num)) :=
  ⟨productBandedSeedR3 (1/8) le_rfl (by norm_num)⟩

example : B2S2R3 (productCollarBandR3 (1/8) le_rfl (by norm_num)) :=
  product_b2s2R3_holds (1/8) le_rfl (by norm_num)

noncomputable example : B2CReferenceRegularEndsBand (productCollarBandR3 (1/8) le_rfl (by norm_num)) :=
  product_reference_regular_ends_bandR3 (1/8) le_rfl (by norm_num)

example : B2S4R3 := literal_b2s4
example : B2S5R3 := b2s5_holds

example :
    ∃ (A : AdmissibleInputR3 productBoundaryR2) (S : AdmissibleState A) (p q : W productCapR2),
      (p,q) ∈ B2CInversions S.val ∧ Nonempty (B2CActivePairWindow S p q) :=
  product_active_pair_window_witnessR3

example :
    ∃ D : BoundaryData productTriadR2, AdmissibleInput productTriadR2 D ∧
      Nonempty (MorseState D) ∧ ¬ B2S2 D ∧ IsEmpty (AdmissibleInputR3 D) :=
  old_band_counterexample_excludedR3

example (S : MorseState productBoundaryR2) {x : W productCapR2} (hx : x ∈ Crit S)
    (hval : S.f x = 1/16 ∨ S.f x = 1/8 ∨ S.f x = 3/16) :
    ¬ (∀ z ∈ Crit S, S.f z ∈ Ioo (1/4 : ℝ) (1 - 1/4)) :=
  review_low_critical_values_excludedR3 S hx hval

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P} {Z : RelTriad U}
  {D : BoundaryData Z}

example (A : AdmissibleInputR3 D) : B2S7R3 A := b2s7R3_holds A

example (A : AdmissibleInputR3 D) [SigmaCompactSpace (W U)] :
    B2CAmbientPairBandSupply A → B2S2R3 A :=
  b2s2R3_of_ambient_pair_bands

example (A : AdmissibleInputR3 D) [SigmaCompactSpace (W U)] :
    B2CReferenceRegularEndsBand A → B2S2R3 A :=
  b2s2R3_of_reference_regular_ends_band

example (A : AdmissibleInputR3 D) :
    B2S1R3 A → B2S2R3 A → B2S3R3 A → B2S4R3 → B2S5R3 →
      B2S6R3 A → B2S7R3 A → B2S8R3 A → B2R3 A := b2R3_of_leaves A

#print axioms b2R3_of_leaves
#print axioms connecting_orbits_avoid_collarR3
#print axioms hmark_bandR3
#print axioms hclear_bandR3
#print axioms hOld_bandR3
#print axioms band_cutoff_room_germ
#print axioms b2s7R3_holds
#print axioms b2s7R3_of_active_strip
#print axioms product_b2s2R3_holds
#print axioms b2s2R3_of_ambient_pair_bands
#print axioms b2s2R3_of_reference_regular_ends_band
#print axioms literal_band_cutoff_supply_refutedR3

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  unless Lean.versionString == "4.35.0" do throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let modules := #[
    `B2CActiveCancellationR3, `B2CActivePairWindowR3, `B2CActiveProjectionR3,
    `B2CActiveStripBandR3, `B2CAmbientPairBandR3, `B2CBandCutoffGermR3,
    `B2CBandFlowR3, `B2CBandedMovesR3, `B2CBandedOrderR3,
    `B2CBandedSplitR3, `B2CBoundaryWindowBackgroundR3, `B2CCancellationBandR3,
    `B2CClearWindowOrderingR3,
    `B2CCompactWindowBackgroundR3, `B2CCompactWindowCutoffR3, `B2CCompactWindowStripR3,
    `B2CExcludedTrajectoryCutoffR3, `B2CFiniteWindowR3, `B2CNormalizeReferenceR3,
    `B2CProductAmbientPairR3, `B2CProductBandCounterexamplesR3, `B2CProductBandGeometry,
    `B2CProductOrderingR3, `B2CProtectedBandCorrectedR3, `B2CReadyActiveCutoffR3,
    `B2CReferenceAmbientBandR3, `B2CReferenceRegularEndsR3, `B2CRegularEndsPairBandR3,
    `B2CStateOrbitBandR3, `B2CStatementsR3, `B2CStripBoundaryObstructionR3,
    `B2CDualBandR3, `B2CClosedIntervalFlow,
    `B2COriginalOrderingObstructionR3]
  let mut roots : Array Name := #[]
  for m in modules do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {m}"
    if data.constNames.isEmpty then throwError "No declarations in {m}"
    for n in data.constNames do
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
        -- Lean can emit the same generated simp congruence in several imports.
        -- Its selected declaration still undergoes the closure audit below.
        match n with
        | .str _ "congr_simp" => pure ()
        | _ => throwError "Unexpected declaration owner {n}"
      let some ci := env.find? n | throwError "Unresolved declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden owned declaration {n}"
    roots := roots ++ data.constNames

  let suppliers := #[
    (`Poincare4D.B2S.B2S2, `B2SStatements),
    (`Poincare4D.B2S.B2S4, `B2SLocalStatements),
    (`Poincare4D.B2S.B2S5, `B2SLocalStatements),
    (`Poincare4D.B2S.literal_b2s4, `B2SLiteralLocalBirth),
    (`Poincare4D.B2S.b2s5_holds, `B2S5LiteralAssembly),
    (`Poincare4D.B2S.original_pairRemoval_of_cleared_defect_and_survivor_centers,
      `B2SSurvivorLocalizedPairRemoval),
    (`Poincare4D.NativeRelativeCriticalSwap.exists_original_native_relative_swap,
      `OriginalNativeRelativeSwap),
    (`Poincare4D.ActualNativeCriticalValueShift.eventually_exists_local_bump_shift,
      `LocalBumpShift)]
  for (n, m) in suppliers do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected supplier owner for {n}"
    roots := roots.push n

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut axioms : Array Name := #[]
  let mut pending := roots
  let mut visited : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless visited.contains n do
      visited := visited.insert n
      let some ci := env.find? n | throwError "Unresolved dependency {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Forbidden dependency {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Unexpected axiom {n}"
        axioms := axioms.push n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for rule in v.rules do
          pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  logInfo m!"B2CAuditR3 passed for {roots.size} roots and {visited.size} declarations. Axioms {axioms}"
