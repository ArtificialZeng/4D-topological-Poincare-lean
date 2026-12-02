import B2SOriginalSupportedAscentFlow
import Lean

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap NativeBoundaryFlow RegularLevelSmoothTransport

section
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
variable (C : NativePair S)
variable {K O : Set (W U)} {L : W U → ℝ}
variable (A : OriginalSupportedAscentField C K O L)

#check (exists_originalSupportedAscentField C :
  IsCompact K → IsOpen O →
  O ⊆ originalCancellationRoom D ∩ (S.f ⁻¹' Ioo C.a C.b) →
  ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ L →
  originalLyapunovBad C K L ⊆ O →
  (∀ x ∈ originalLyapunovBad C K L, mfderiv fiveModel 𝓘(ℝ,ℝ) L x ≠ 0) →
  Nonempty (OriginalSupportedAscentField C K O L))

#check (A.exists_complete_native_solution :
  (∀ x ∈ O, nativeModel.IsInteriorPoint x) →
  HasNativeCompleteSolutionFamily U (toNativeField A.field))

#check (A.exists_complete_smooth_native_flow :
    (∀ x ∈ O, nativeModel.IsInteriorPoint x) →
    ∃ Φ : W U → ℝ → W U,
      (∀ x, Φ x 0 = x) ∧ (∀ x, IsMIntegralCurve (Φ x) (toNativeField A.field)) ∧
      (∀ x s t, Φ x (t + s) = Φ (Φ x s) t) ∧
      ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞ (fun q : ℝ × W U => Φ q.2 q.1) ∧
      (∀ x t, (Φ x t ∈ range (bottom (U : Set P)) ↔ x ∈ range (bottom (U : Set P))) ∧
        (Φ x t ∈ range (top (U : Set P)) ↔ x ∈ range (top (U : Set P))) ∧
        (Φ x t ∈ tsupport (toNativeField A.field) ↔ x ∈ tsupport (toNativeField A.field))) ∧
      ∀ x, x ∉ tsupport (toNativeField A.field) → ∀ t, Φ x t = x)

end

open Lean Elab Command
run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let owned := #[`B2SOriginalLocalAscent, `B2SOriginalCompactAscent,
    `B2SOriginalSupportedAscentField, `B2SOriginalSupportedAscentFlow]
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
      (`B2SSweptClearanceTarget, ``originalCancellationRoom),
      (`B2SData, ``InteriorSupport),
      (`B2SData, ``NativePair.strip),
      (`NativeRelativeGradientFlow, ``RelativeGradientFlow.ends),
      (`B2SOriginalRecenterDerivative, ``original_native_time_derivative_zero),
      (`CappedNativeCompleteness, ``exists_capped_complete_solution_family),
      (`NativeSmoothRegularFlow, ``exists_smooth_native_complete_family),
      (`NativeFieldModelTransport, ``toNativeField_smooth),
      (`Mathlib.Geometry.Manifold.BumpFunction, ``SmoothBumpFunction.nhds_basis_tsupport),
      (`Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection, ``ContMDiffOn.smul_section_of_tsupport)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  for m in #[`DifferentialGeometry.Topology.Morse.Cancellation.Crossing.CrossFieldBand,
      `DifferentialGeometry.Topology.Morse.Cancellation.Crossing.CrossFieldDynamics] do
    if (env.getModuleIdx? m).isSome then throwError "Reference cancellation import {m}"
  logInfo m!"B2S_ORIGINAL_SUPPORTED_ASCENT_PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

end Poincare4D.B2S
