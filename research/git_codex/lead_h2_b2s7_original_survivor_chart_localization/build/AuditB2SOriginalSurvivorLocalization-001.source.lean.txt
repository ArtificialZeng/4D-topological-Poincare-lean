import B2SSurvivorLocalizedPairRemoval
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

variable (X : OneCrossing C)

variable (F : OriginalSurvivorChartScaleFamily C) {p : W U} (hp : p ∈ Crit S \ {C.p,C.q})

#check (exists_originalSurvivorLocalScale hp.1 :
    ∀ {N : Set (W U)}, IsOpen N → p ∈ N → Nonempty (OriginalSurvivorLocalScale hp.1 N))

#check (exists_originalSurvivorChartScaleFamily C :
    Disjoint (Crit S \ {C.p,C.q}) (closure D.N) →
    Nonempty (OriginalSurvivorChartScaleFamily C))

#check (F.model p hp :
    ∀ (y : Fin 5 → ℝ), ‖y‖ < (F.chart p hp).r₀ →
      let d := F.chart p hp
      mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) d.χ.symm (d.χ y)
        (F.factor (d.χ y) • S.V (d.χ y)) = ModelField.modelField d.k d.r₀ y)

#check (F.support_in :
    tsupport (fun x => F.factor x - 1) ⊆
      originalCancellationRoom D ∩ (S.f ⁻¹' Icc C.a C.b)ᶜ)

#check (exists_survivorLocalized_ascent_cancellation X A T :
    T.cancellationField = A.field →
    originalCalibratedHeightSupport T ⊆ originalCancellationRoom D →
    Disjoint (Crit S \ {C.p,C.q}) (closure D.N) →
    Nonempty (OriginalSupportedAscentCancellation A T))

#check (original_pairRemoval_of_cleared_defect_and_survivor_centers X :
    closure (range X.gamma) ⊆ originalCancellationRoom D →
    originalSweep C (C.b-C.a) (originalStripUnitDefect C) ∩
      S.f ⁻¹' Ioo C.a C.b ⊆ originalCancellationRoom D →
    Disjoint (Crit S \ {C.p,C.q}) (closure D.N) →
    PairRemoval C)

end

open Lean Elab Command
run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let owned := #[`B2SSurvivorChartLocalScale, `B2SSurvivorChartScaleFamily,
    `B2SSurvivorLocalizedState, `B2SSurvivorLocalizedPairRemoval]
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
      (`B2SOriginalFieldSplice, ``exists_originalFieldSplice),
      (`B2SOriginalFieldSplice, ``OriginalFieldSplice.field_outer),
      (`B2SOriginalFieldSplice, ``OriginalFieldSplice.inner_germ),
      (`B2SOriginalAlignmentRates, ``originalModelFieldRatio),
      (`B2SOriginalAlignmentRates, ``originalModelFieldRatio_smooth),
      (`B2SOriginalAlignmentRates, ``originalModelFieldRatio_pos),
      (`B2SOriginalAlignmentRates, ``original_rate_of_positive_smul),
      (`B2SSupportedAscentChartClearance, ``original_surviving_critical_center_outside_closed_strip),
      (`B2SSupportedAscentHeightCore, ``original_calibrated_eq_off_heightSupport),
      (`B2SSupportedAscentHeightCore, ``originalCalibratedHeightSupport_compact),
      (`B2SSupportedAscentHeightCore, ``original_heightSupport_room_of_old_defect),
      (`B2SOriginalCalibratedStateSplice, ``calibratedSplice_negative),
      (`B2SOriginalTransitDescent, ``original_calibrated_germ_of_off_band),
      (`B2SOriginalTransitDescent, ``original_calibrated_critical_set),
      (`B2SOriginalTransitDescent, ``original_calibrated_transit_negative),
      (`B2SOriginalMarkedDefectClearance, ``exists_original_transit_with_cleared_changeSweep),
      (`B2SCentralLyapunov, ``exists_originalCentralLyapunovBand),
      (`B2SWholeLyapunov, ``exists_originalWholeLyapunov),
      (`B2SSupportedAscentStateSplice, ``OriginalSupportedAscentCancellation.pairRemoval),
      (`B2SFixedCollarTarget, ``PairRemoval),
      (`B2SData, ``MorseState.model)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  if seen.contains ``originalStateChartFootprint || seen.contains ``exists_originalSupportedAscentCancellation then
    throwError "The new state unexpectedly depends on the old whole-chart footprint assembly"
  for m in #[`DifferentialGeometry.Topology.Morse.Cancellation.Crossing.CrossFieldBand,
      `DifferentialGeometry.Topology.Morse.Cancellation.Crossing.CrossFieldDynamics] do
    if (env.getModuleIdx? m).isSome then throwError "Reference cancellation import {m}"
  logInfo m!"B2S_ORIGINAL_SURVIVOR_LOCALIZATION_PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

end Poincare4D.B2S
