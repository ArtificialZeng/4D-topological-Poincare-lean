import B2SOriginalMarkedDefectClearance
import Lean

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap NativeBoundaryFlow RegularLevelSmoothTransport NativeFlow
open NativeCancelTimeCalculus NativeCancelDynamicsTools
open DifferentialGeometry.Topology.GradientLikeStrip

section
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
variable {K O : Set (W U)} {L : W U → ℝ}
variable (A : OriginalSupportedAscentField C K O L)

variable {c : SourceData fiveModel S.f C.a C.b} (T : Transit c)

#check (originalStripUnitDefect_subset_balls C :
    originalStripUnitDefect C ⊆ C.strip.closedSmallBalls)

#check (A.defectCalibrationSweep_subset : A.defectCalibrationSweep ⊆ A.calibrationSweep)

#check (A.chosen_times_off_defectCalibrationSweep T :
    T.cancellationField = A.field →
    ∀ {x : W U}, x ∉ A.defectCalibrationSweep →
      T.τ₀ x = S.f x - C.a ∧ T.τ₁ x = C.b - S.f x)

#check (A.calibrated_germs_on_physical_ends T :
    T.cancellationField = A.field →
    (∀ x ∈ A.changeSupport, nativeModel.IsInteriorPoint x) →
    ∀ {x : W U}, x ∈ range (bottom (U : Set P)) ∪ range (top (U : Set P)) →
      (NativeRelativeCancelTransit.calibrated T =ᶠ[𝓝 x] S.f) ∧
      (∀ᶠ y in 𝓝 x, T.cancellationField y = C.strip.V y))

#check (A.calibrated_germs_on_original_endfaces T :
    T.cancellationField = A.field →
    ∀ {x : W U}, x ∈ Z.lower ∪ Z.upper →
      (NativeRelativeCancelTransit.calibrated T =ᶠ[𝓝 x] S.f) ∧
      (∀ᶠ y in 𝓝 x, T.cancellationField y = C.strip.V y))

#check (original_defectSweep_clear_of_marked_unit (C := C) :
    ∀ {N : Set (W U)}, IsOpen N → closure D.N ⊆ N →
    (∀ x ∈ N, ∀ t ∈ Icc (-(C.b-C.a)) (C.b-C.a),
      S.f (C.flow.flow t x) ∈ Icc C.a C.b →
      dfV fiveModel S.f C.strip.V (C.flow.flow t x) = -1) →
    Disjoint (originalSweep C (C.b-C.a) (originalStripUnitDefect C)) (closure D.N))

#check (A.marked_calibration_of_oldDefect_clear T :
    T.cancellationField = A.field →
    originalSweep C (C.b-C.a) A.changeSupport ⊆ originalCancellationRoom D →
    Disjoint (originalSweep C (C.b-C.a) (originalStripUnitDefect C)) (closure D.N) →
    EqOn (NativeRelativeCancelTransit.calibrated T) D.base D.N ∧
    ∃ M : Set (W U), IsOpen M ∧ closure D.N ⊆ M ∧
      ∀ x ∈ M, (NativeRelativeCancelTransit.calibrated T =ᶠ[𝓝 x] S.f) ∧
        (∀ᶠ y in 𝓝 x, T.cancellationField y = C.strip.V y))

#check @exists_original_transit_with_cleared_changeSweep
end

open Lean Elab Command
run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let owned := #[`B2SOriginalStripUnitDefect, `B2SOriginalDefectCalibration,
    `B2SOriginalMarkedDefectClearance]
  let mut roots : Array Name := #[]
  for m in owned do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {m}"
    if data.constNames.isEmpty then throwError "Missing owned declarations in {m}"
    for n in data.constNames do
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
        throwError "Unexpected declaration origin {n}"
      let some ci := env.find? n | throwError "Unresolved owned declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Rejected owned declaration {n}"
    roots := roots ++ data.constNames
    logInfo m!"OWNED_MODULE {m} declarations={data.constNames.size}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unresolved closure declaration {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Rejected closure declaration {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Unexpected axiom {n}"
        axioms := axioms.insert n
      let values := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match ci with
        | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all ++ v.rules.map RecursorRule.ctor
        | _ => []
      for d in structural do
        unless seen.contains d do pending := pending.push d
      for e in values.push ci.type do
        for d in e.getUsedConstants do
          unless seen.contains d do pending := pending.push d
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toList}"
  for (m,n) in #[
      (`B2SOriginalModifiedTransitProducer, ``exists_original_modified_native_transit),
      (`B2SOriginalSupportedAscentField, ``OriginalSupportedAscentField.agreement),
      (`B2SOriginalSupportedAscentField, ``OriginalSupportedAscentField.protected_agreement),
      (`B2SOriginalModifiedSweep, ``OriginalSupportedAscentField.calibrationSweep),
      (`B2SSweptClearanceTarget, ``originalSweep),
      (`B2SSweptClearanceTarget, ``OriginalSweptRoom.sweep_in),
      (`B2SSweptClearance, ``exists_stripWidth_sweptRoom),
      (`B2SSweptClearance, ``originalSweep_compact),
      (`B2SSweptCalibration, ``mem_originalSweep_iff),
      (`NativeNormalChartInterior, ``NormalChartInterior.morseNormalChart_ball_interior),
      (`NativeGradientFlowLaws, ``RelativeGradientFlow.flow_interior_iff),
      (`NativeCancelDynamicsTools, ``integralCurve_eq_on_Icc_of_agree),
      (`NativeCancelDynamicsTools, ``integralCurve_eq_on_Icc_neg_of_agree),
      (`NativeAvoidingTransit, ``NativeAvoidingTransit.chosen_times_of_finite_avoidance),
      (`NativeRelativeCancelTransit, ``NativeRelativeCancelTransit.calibrated_eq_of_times),
      (`B2SData, ``MorseState.fixed)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  for m in #[`DifferentialGeometry.Topology.Morse.Cancellation.Crossing.CrossFieldBand,
      `DifferentialGeometry.Topology.Morse.Cancellation.Crossing.CrossFieldDynamics] do
    if (env.getModuleIdx? m).isSome then throwError "Reference cancellation import {m}"
  logInfo m!"B2S_ORIGINAL_MARKED_SWEEP_CLEARANCE_PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

end Poincare4D.B2S
