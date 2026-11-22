import B2SOriginalModifiedTransitProducer
import B2SOriginalModifiedBackwardCollar
import Lean

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap NativeBoundaryFlow RegularLevelSmoothTransport NativeFlow NativeCancelTimeCalculus
open DifferentialGeometry.Topology.GradientLikeStrip

section
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
variable {K O : Set (W U)} {L : W U → ℝ}
variable (A : OriginalSupportedAscentField C K O L)

#check (A.modified_first_upper_bounded :
    IsCompact K → IsOpen O → O ⊆ K → O ⊆ S.f ⁻¹' Ioo C.a C.b → OriginalNoReturn C K O →
    ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ L → (∀ p ∈ ({C.p,C.q} : Finset (W U)), p ∈ K) →
    ∃ B : ℝ, 0 < B ∧ ∀ {γ : ℝ → W U}, IsMIntegralCurve γ (toNativeField A.field) →
      S.f (γ 0) ∈ Icc C.a C.b → ∃ t ∈ Icc 0 B, S.f (γ (-t)) = C.b ∧
        (∀ u ∈ Icc 0 t, S.f (γ (-u)) ∈ Icc C.a C.b) ∧
        ∀ u ∈ Ico 0 t, S.f (γ (-u)) < C.b)

#check (A.modified_reverse_upper_collar :
    O ⊆ S.f ⁻¹' Ioo C.a C.b → ∃ w : ℝ, 0 < w ∧ 2*w < C.b-C.a ∧
      ∀ {γ : ℝ → W U}, IsMIntegralCurve γ (toNativeField A.field) →
      ∀ t : ℝ, 0 ≤ t →
        (∀ u ∈ Icc 0 t, S.f (γ (-u)) ∈ Icc (C.b-w) C.b) →
        S.f (γ (-t)) = S.f (γ 0) + t)

#check (A.modified_first_times_translate :
    O ⊆ S.f ⁻¹' Ioo C.a C.b →
    ∀ {Φ : W U → ℝ → W U}, (∀ x, IsMIntegralCurve (Φ x) (toNativeField A.field)) →
    (∀ x s t, Φ x (t+s) = Φ (Φ x s) t) →
    ∀ {x : W U}, S.f (Φ x 0) ∈ Icc C.a C.b → ∀ {l u s : ℝ},
    OriginalFirstLowerTime (S.f ∘ Φ x) C.a l →
    OriginalFirstUpperTime (S.f ∘ Φ x) C.b u →
    s ∈ Icc (-u) l →
    OriginalFirstLowerTime (S.f ∘ Φ (Φ x s)) C.a (l-s) ∧
    OriginalFirstUpperTime (S.f ∘ Φ (Φ x s)) C.b (u+s))

#check (A.exists_native_transit_on_original_modified_flow :
    IsCompact K → IsOpen O → O ⊆ K → O ⊆ S.f ⁻¹' Ioo C.a C.b → OriginalNoReturn C K O →
    ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ L → (∀ p ∈ ({C.p,C.q} : Finset (W U)), p ∈ K) →
    ∀ {Φ : W U → ℝ → W U}, (∀ x, Φ x 0 = x) →
    (∀ x, IsMIntegralCurve (Φ x) (toNativeField A.field)) →
    (∀ x s t, Φ x (t+s) = Φ (Φ x s) t) →
    ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞ (fun z : ℝ × W U => Φ z.2 z.1) →
    ∃ (c : SourceData fiveModel S.f C.a C.b) (T : Transit c),
      T.cancellationField = A.field ∧ ∀ x t, T.cancellationFlow t x = Φ x t)

#check @exists_original_modified_native_transit

end

open Lean Elab Command
run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let owned := #[`B2SOriginalModifiedReverseComparison, `B2SOriginalModifiedReverseDeparture,
    `B2SOriginalModifiedSignedCollar, `B2SOriginalModifiedReverseCapture,
    `B2SOriginalModifiedFirstTimes, `B2SOriginalModifiedExteriorRates,
    `B2SOriginalModifiedNativeTransit, `B2SOriginalModifiedTransitProducer,
    `B2SOriginalModifiedBackwardCollar]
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
      (`B2SOriginalModifiedFlowComparison, ``OriginalSupportedAscentField.modified_eq_old_through_avoidance),
      (`B2SOriginalModifiedFlowQuantitative, ``OriginalSupportedAscentField.modified_compact_exit_bound),
      (`B2SOriginalModifiedFlowQuantitative, ``original_integral_curve_rate),
      (`B2SOriginalModifiedHeightCollars, ``OriginalSupportedAscentField.modified_unit_height_collars),
      (`B2SOriginalModifiedFlowCapture, ``OriginalSupportedAscentField.modified_first_lower_bounded),
      (`B2SOriginalModifiedFlowDeparture, ``original_noReturn_room_in_compact),
      (`B2SOriginalSupportedAscentField, ``OriginalSupportedAscentField.bad_interior),
      (`B2SOriginalSupportedAscentField, ``OriginalSupportedAscentField.agreement),
      (`B2SOriginalSupportedAscentField, ``exists_originalSupportedAscentField),
      (`B2SOriginalSupportedAscentFlow, ``OriginalSupportedAscentField.exists_complete_smooth_native_flow),
      (`B2SCrossingEscape, ``originalBand_compact),
      (`NativeGradientFlowModel, ``jointFlow_smooth_five_of_native),
      (`NativeGradientFlowLaws, ``RelativeGradientFlow.f_flow_antitone),
      (`NativeCancelTimeCalculus, ``NativeCancelTimeCalculus.SourceData),
      (`NativeCancelTimeCalculus, ``NativeCancelTimeCalculus.Transit)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  for m in #[`DifferentialGeometry.Topology.Morse.Cancellation.Crossing.CrossFieldBand,
      `DifferentialGeometry.Topology.Morse.Cancellation.Crossing.CrossFieldDynamics] do
    if (env.getModuleIdx? m).isSome then throwError "Reference cancellation import {m}"
  logInfo m!"B2S_ORIGINAL_MODIFIED_FLOW_REVERSE_PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

end Poincare4D.B2S
