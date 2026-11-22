import B2SOriginalModifiedFlowCapture
import Lean

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap NativeBoundaryFlow RegularLevelSmoothTransport NativeFlow
open DifferentialGeometry.Topology.GradientLikeStrip

section
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
variable {K O : Set (W U)} {L : W U → ℝ}
variable (A : OriginalSupportedAscentField C K O L)

#check (A.modified_eq_old_through_avoidance :
    ∀ {γ : ℝ → W U}, IsMIntegralCurve γ (toNativeField A.field) → ∀ {s T : ℝ},
    (∀ t ∈ Ico s T, γ t ∉ A.changeSupport) →
    ∀ t ∈ Icc s T, γ t = C.flow.flow (t-s) (γ s))

#check (A.modified_first_lower_bounded :
    IsCompact K → IsOpen O → O ⊆ K → O ⊆ S.f ⁻¹' Ioo C.a C.b → OriginalNoReturn C K O →
    ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ L → (∀ p ∈ ({C.p,C.q} : Finset (W U)), p ∈ K) →
    ∃ B : ℝ, 0 < B ∧ ∀ {γ : ℝ → W U}, IsMIntegralCurve γ (toNativeField A.field) →
      S.f (γ 0) ∈ Icc C.a C.b → ∃ t ∈ Icc 0 B, S.f (γ t) = C.a ∧
        (∀ u ∈ Icc 0 t, S.f (γ u) ∈ Icc C.a C.b) ∧
        ∀ u ∈ Ico 0 t, C.a < S.f (γ u))

#check (A.modified_unit_height_collars :
    O ⊆ S.f ⁻¹' Ioo C.a C.b →
    ∃ w : ℝ, 0 < w ∧ 2*w < C.b-C.a ∧
      ∀ x, S.f x ∈ Icc C.a (C.a+w) ∪ Icc (C.b-w) C.b →
        x ∉ A.changeSupport ∧ dfV fiveModel S.f A.field x = -1)

#check @exists_original_modified_flow_passage

end

open Lean Elab Command
run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let owned := #[`B2SOriginalModifiedFlowComparison, `B2SOriginalModifiedFlowQuantitative,
    `B2SOriginalModifiedFlowDeparture, `B2SOriginalModifiedHeightCollars,
    `B2SOriginalModifiedFlowCapture]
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
      (`B2SOriginalSupportedAscentField, ``exists_originalSupportedAscentField),
      (`B2SOriginalSupportedAscentField, ``OriginalSupportedAscentField.uniform_rate),
      (`B2SOriginalSupportedAscentField, ``OriginalSupportedAscentField.bad_interior),
      (`B2SOriginalSupportedAscentField, ``OriginalSupportedAscentField.agreement),
      (`B2SOriginalSupportedAscentFlow, ``OriginalSupportedAscentField.exists_complete_smooth_native_flow),
      (`B2SCrossingNoReturn, ``originalCrossingNoReturn_holds),
      (`B2SCrossingNoReturn, ``original_closedOrbit_strictBand),
      (`B2SCrossingEscape, ``originalBand_compact),
      (`B2SSweptClearance, ``crossing_closure_physical_interior),
      (`B2SCollarCrossingOrbit, ``crossing_closure_range),
      (`NativeFlowUniqueness, ``NativeFlow.integralCurveAt_eventuallyEq),
      (`NativeGradientFlowModel, ``integralCurve_five_of_native),
      (`NativeGradientFlowLaws, ``RelativeGradientFlow.f_flow_antitone),
      (`DifferentialGeometry.Topology.Morse.Strip.StripFlow, ``Icc_subset_of_isClosed_of_step)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  for m in #[`DifferentialGeometry.Topology.Morse.Cancellation.Crossing.CrossFieldBand,
      `DifferentialGeometry.Topology.Morse.Cancellation.Crossing.CrossFieldDynamics] do
    if (env.getModuleIdx? m).isSome then throwError "Reference cancellation import {m}"
  logInfo m!"B2S_ORIGINAL_MODIFIED_FLOW_CAPTURE_PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

end Poincare4D.B2S
