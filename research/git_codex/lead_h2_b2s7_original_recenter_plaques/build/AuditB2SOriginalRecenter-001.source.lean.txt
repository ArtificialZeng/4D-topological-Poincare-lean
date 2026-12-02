import B2SOriginalRecenterTransverse
import Lean

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap LowerModel

section
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
  {X : OneCrossing C} (B : OriginalCommonRegularTube X)

#check (B.recenter_original_plaques : ∀ {s : ℝ}, s ∈ Ioo B.cp B.cq →
  ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
    (∀ z ∈ Metric.ball 0 r,
      B.recenterPlaque s (X.u z) ∈ B.domain ∧
      S.f (B.recenterPlaque s (X.u z)) = s ∧
      Tendsto (fun t => C.flow.flow t (B.recenterPlaque s (X.u z))) atBot (𝓝 C.q)) ∧
    (∀ z ∈ Metric.ball 0 r,
      B.recenterPlaque s (X.v z) ∈ B.domain ∧
      S.f (B.recenterPlaque s (X.v z)) = s ∧
      Tendsto (fun t => C.flow.flow t (B.recenterPlaque s (X.v z))) atTop (𝓝 C.p)))

#check (B.recenter_transverse : ∀ {s : ℝ}, s ∈ Ioo B.cp B.cq →
  LinearMap.range (mfderiv 𝓘(ℝ,Fin (Index S C.q - 1) → ℝ) nativeModel
    (B.recenterPlaque s ∘ X.u) 0).toLinearMap ⊔
  LinearMap.range (mfderiv 𝓘(ℝ,Fin (5 - Index S C.p - 1) → ℝ) nativeModel
    (B.recenterPlaque s ∘ X.v) 0).toLinearMap =
  LinearMap.ker (mfderiv nativeModel 𝓘(ℝ,ℝ) S.f (X.gamma (B.plaqueTime s))).toLinearMap)

end

open Lean Elab Command
run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let owned := #[`B2SOriginalRecenterPlaques, `B2SOriginalRecenterTrajectories,
    `B2SOriginalRecenterDerivative, `B2SOriginalRecenterKernel, `B2SOriginalRecenterTransverse]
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
      (`B2SCommonRegularTarget, ``OriginalCommonRegularTube.center),
      (`B2SCommonRegularTarget, ``OriginalCommonRegularTube.move_height),
      (`B2SCommonRegularRead, ``OriginalCommonRegularTube.domain_safe),
      (`B2SCommonRegularRead, ``OriginalCommonRegularTube.unit_rate),
      (`B2SStatements, ``OneCrossing.orbit),
      (`B2SStatements, ``OneCrossing.transverse),
      (`B2SStatements, ``OneCrossing.v_limit),
      (`B2SStatements, ``OneCrossing.u_limit),
      (`B2SOriginalLowerModelSection, ``originalOrbit_strict_heights),
      (`B2SCollarCrossingOrbit, ``crossing_gamma_ne_endpoints),
      (`NativeRelativeGradientFlow, ``RelativeGradientFlow.native_integral),
      (`NativeRelativeGradientFlow, ``RelativeGradientFlow.native_smooth),
      (`NativeRegularFlowDomain, ``RelativeGradientFlow.f_π)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  for m in #[`DifferentialGeometry.Topology.Morse.Cancellation.Crossing.CrossFieldBand,
      `DifferentialGeometry.Topology.Morse.Cancellation.Crossing.CrossFieldLift] do
    if (env.getModuleIdx? m).isSome then throwError "Reference cancellation import {m}"
  logInfo m!"B2S_ORIGINAL_RECENTER_PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

end Poincare4D.B2S
