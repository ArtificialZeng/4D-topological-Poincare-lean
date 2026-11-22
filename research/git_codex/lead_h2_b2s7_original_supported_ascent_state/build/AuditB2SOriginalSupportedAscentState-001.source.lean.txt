import B2SSupportedAscentWholeLyapunovState
import Lean

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap NativeBoundaryFlow RegularLevelSmoothTransport NativeFlow
open NativeCancelTimeCalculus NativeCancelDynamicsTools NativeRelativeCancelTransit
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

variable (X : OneCrossing C) (Q : OriginalSupportedAscentCancellation A T)

#check (originalCalibratedHeightSupport_subset_defect_core A T :
    T.cancellationField = A.field →
    originalCalibratedHeightSupport T ⊆ A.defectCalibrationSweep ∩
      S.f ⁻¹' Icc (C.a+c.η₀/2) (C.b-c.η₀/2))

#check (exists_originalSupportedAscentCancellation X A T :
    T.cancellationField = A.field →
    originalCalibratedHeightSupport T ⊆ originalCancellationRoom D →
    Disjoint (originalCalibratedHeightSupport T)
      (originalStateChartFootprint S (Crit S \ {C.p,C.q})) →
    Nonempty (OriginalSupportedAscentCancellation A T))

#check (Q.changes : Changes S Q.state)
#check (Q.pairRemoval : PairRemoval C)
#check (Q.protected_collar :
    ∀ {x : W U}, x ∈ closure D.N →
      Q.state.f =ᶠ[𝓝 x] S.f ∧ ∀ᶠ y in 𝓝 x, Q.state.V y = S.V y)
#check (original_surviving_critical_center_outside_closed_strip (C := C) :
    ∀ {p : W U}, p ∈ Crit S \ {C.p,C.q} → S.f p < C.a ∨ C.b < S.f p)
#check (original_surviving_chartFootprint_avoids_open_strip (C := C) :
    (∀ p (hp : p ∈ Crit S \ {C.p,C.q}),
       let d := S.chart p hp.1.1 hp.1.2
       (∀ y : Fin 5 → ℝ, ‖y‖ ≤ d.R → S.f (d.χ y) ≤ C.a) ∨
       (∀ y : Fin 5 → ℝ, ‖y‖ ≤ d.R → C.b ≤ S.f (d.χ y))) →
    Disjoint (S.f ⁻¹' Ioo C.a C.b)
      (originalStateChartFootprint S (Crit S \ {C.p,C.q})))

#check @OriginalWholeLyapunov.exists_supported_ascent_cancellation
#check @OriginalWholeLyapunov.pairRemoval_of_defect_and_chart_heights
#check @original_pairRemoval_of_cleared_defect_and_surviving_charts

end

open Lean Elab Command
run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let owned := #[`B2SSupportedAscentHeightCore, `B2SSupportedAscentStateSplice,
    `B2SSupportedAscentChartClearance, `B2SSupportedAscentWholeLyapunovState]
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
      (`B2SOriginalDefectCalibration, ``OriginalSupportedAscentField.calibrated_eq_old_off_defectCalibrationSweep),
      (`B2SOriginalDefectCalibration, ``OriginalSupportedAscentField.defectCalibrationSweep_eq_union),
      (`B2SOriginalMarkedDefectClearance, ``exists_original_transit_with_cleared_changeSweep),
      (`B2SWholeLyapunov, ``OriginalWholeLyapunov.exact_supplier),
      (`B2SWholeLyapunov, ``exists_originalWholeLyapunov),
      (`B2SCentralLyapunov, ``exists_originalCentralLyapunovBand),
      (`B2SOriginalFieldSplice, ``exists_originalFieldSplice),
      (`B2SOriginalFieldSplice, ``OriginalFieldSplice.outer_germ),
      (`B2SOriginalFieldSplice, ``OriginalFieldSplice.inner_germ),
      (`B2SOriginalCalibratedStateSplice, ``originalCalibratedStateSplice),
      (`B2SOriginalCalibratedStateSplice, ``originalHeight_survivor_notMem_splice),
      (`B2SOriginalCalibratedStateSplice, ``originalStateChartFootprint),
      (`B2SOriginalTransitDescent, ``original_calibrated_eq_of_low),
      (`B2SOriginalTransitDescent, ``original_calibrated_eq_of_high),
      (`B2SOriginalTransitDescent, ``original_calibrated_range),
      (`B2SOriginalTransitDescent, ``original_calibrated_critical_set),
      (`B2SOriginalTransitDescent, ``original_calibrated_transit_negative),
      (`B2SFixedCollarTarget, ``PairRemoval),
      (`B2SData, ``Changes)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  if seen.contains ``exists_originalAlignedCancellation then
    throwError "The chosen supported-ascent state unexpectedly uses the older k.field-specific assembly"
  for m in #[`DifferentialGeometry.Topology.Morse.Cancellation.Crossing.CrossFieldBand,
      `DifferentialGeometry.Topology.Morse.Cancellation.Crossing.CrossFieldDynamics] do
    if (env.getModuleIdx? m).isSome then throwError "Reference cancellation import {m}"
  logInfo m!"B2S_ORIGINAL_SUPPORTED_ASCENT_STATE_PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

end Poincare4D.B2S
