import B2CBirthMiddleGraphsR3b
import B2CA3OrderingR3b
import B2CAlignedMorseChartR3b
import B2CBirthCoordinateChartR3b
import B2CBirthNormalR3b
import B2CBirthVelocityR3b
import B2CClearanceR3b
import B2CExteriorReferenceR3b
import B2CFlowSegmentR3b
import B2CLocalNormalizationR3b
import B2CNativeWideBirthR3b
import B2COrderedCancellationR3b
import B2COrderingAmbientR3b
import B2CProductAxisLimitsR3b
import B2CProductAxisOrbitR3b
import B2CProductBandCounterexamplesR3
import B2CProductBandGeometry
import B2CProductBirthBoxR3b
import B2CProductBornStateR3b
import B2CProductConnectingConfinementR3b
import B2CProductConnectingUniquenessR3b
import B2CProductCrossingSectionsR3b
import B2CProductCubicBackgroundR3b
import B2CProductCubicStripR3b
import B2CProductDynamicsBoundR3b
import B2CProductDynamicsDataR3b
import B2CProductFieldShapeR3b
import B2CProductMidlevelTangentR3b
import B2CProductNativePairR3b
import B2CProductStripChartsR3b
import B2CProductStripReadR3b
import B2CProtectedBandCorrectedR3
import B2CSmallBirthRadiusR3b
import B2CStatementsR3b
import B2CStripFormulaR3b
import B2CWideLocalBirthR3b
import B2CZeroOneIterationR3b
import Lean
set_option autoImplicit false
open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

example : B2S1R3b compactProductA3b :=
  ⟨productBandedSeedR3 (1/8) le_rfl (by norm_num)⟩

example : B2S2R3b compactProductA3b := product_b2s2R3b_holds (1/8) le_rfl (by norm_num)
example : B2S4R3b := literal_b2s4
example : B2S5R3b := b2s5_holds

example : ∃ (S : AdmissibleState compactProductA3b) (C : NativePair S.val)
    (gamma : ℝ → ProductNativeR3b),
    B2CActiveStripBand compactProductA3b S.val C.strip ∧ Crit S.val = {C.p,C.q} ∧
    (∀ s t, gamma (s+t) = C.flow.flow s (gamma t)) ∧ range gamma ⊆ C.tube ∧
    Tendsto gamma atTop (𝓝 C.p) ∧ Tendsto gamma atBot (𝓝 C.q) :=
  exists_product_active_connecting_orbitR3b

example :
    ∃ D : BoundaryData productTriadR2, AdmissibleInput productTriadR2 D ∧
      Nonempty (MorseState D) ∧ ¬ B2S2 D ∧ IsEmpty (AdmissibleInputR3 D) :=
  old_band_counterexample_excludedR3

example (S : MorseState productBoundaryR2) {x : ProductNativeR3b} (hx : x ∈ Crit S)
    (hv : S.f x = 1/16 ∨ S.f x = 1/8 ∨ S.f x = 3/16) :
    ¬ (∀ z ∈ Crit S, S.f z ∈ Ioo (1/4 : ℝ) (1 - 1/4)) :=
  review_low_critical_values_excludedR3 S hx hv

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P} {Z : RelTriad U}
  {D : BoundaryData Z}

example (A : AdmissibleInputR3 D) : B2S7R3b A := b2s7R3b_holds A
example (A : AdmissibleInputR3 D) [SecondCountableTopology P] :
    B2CReferenceRegularEndsBand A → B2S2R3b A :=
  b2s2R3b_of_reference_regular_ends

example (A : AdmissibleInputR3 D) : B2CZeroOneCrossingSupplyR3b A → B2S3R3b A :=
  b2s3R3b_of_zero_one_crossings

example (A : AdmissibleInputR3 D) :
    B2S1R3b A → B2S2R3b A → B2S3R3b A → B2S4R3b → B2S5R3b →
      B2S6R3b A → B2S7R3b A → B2S8R3b A → B2R3b A := b2R3b_of_leaves A

example {B : B2CProductBornStateR3b} (G : B2CProductCubicStripR3b B)
    (R : B2CProductCrossingSectionsR3b G) :
    ∃ T : AdmissibleState compactProductA3b, Changes B.T.val T.val ∧ Crit T.val = ∅ :=
  product_cancellation_of_sectionsR3b G R

#print axioms product_cancellation_of_sectionsR3b
#print axioms B2CProductCubicStripR3b.connecting_unique
#print axioms product_midlevel_tangent_splitR3b
#print axioms exists_cubic_middle_graphsR3b
#print axioms b2R3b_of_leaves
#print axioms b2s7R3b_holds
#print axioms exists_product_active_connecting_orbitR3b
#print axioms band_cutoff_room_germR3b
#print axioms admissible_exterior_reference_obstructionR3b
#print axioms b2s2R3b_of_reference_regular_ends
#print axioms Poincare4D.H2F.b2s2R3b_on_marked_A3
#print axioms b2s3R3b_of_zero_one_crossings

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  unless Lean.versionString == "4.35.0" do throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let modules := #[
    `B2CBirthMiddleGraphsR3b,
    `B2CA3OrderingR3b, `B2CAlignedMorseChartR3b, `B2CBirthCoordinateChartR3b,
    `B2CBirthNormalR3b, `B2CBirthVelocityR3b, `B2CClearanceR3b,
    `B2CExteriorReferenceR3b, `B2CFlowSegmentR3b, `B2CLocalNormalizationR3b,
    `B2CNativeWideBirthR3b, `B2COrderedCancellationR3b, `B2COrderingAmbientR3b,
    `B2CProductAxisLimitsR3b, `B2CProductAxisOrbitR3b, `B2CProductBirthBoxR3b,
    `B2CProductBornStateR3b, `B2CProductConnectingConfinementR3b, `B2CProductConnectingUniquenessR3b,
    `B2CProductCrossingSectionsR3b, `B2CProductCubicBackgroundR3b, `B2CProductCubicStripR3b,
    `B2CProductDynamicsBoundR3b, `B2CProductDynamicsDataR3b, `B2CProductFieldShapeR3b,
    `B2CProductMidlevelTangentR3b, `B2CProductNativePairR3b, `B2CProductStripChartsR3b,
    `B2CProductStripReadR3b, `B2CSmallBirthRadiusR3b, `B2CStatementsR3b,
    `B2CStripFormulaR3b, `B2CWideLocalBirthR3b, `B2CZeroOneIterationR3b]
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
  logInfo m!"B2CAuditR3b passed for {roots.size} roots and {visited.size} declarations. Axioms {axioms}"
