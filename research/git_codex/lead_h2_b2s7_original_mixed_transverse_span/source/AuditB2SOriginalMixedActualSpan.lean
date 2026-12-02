import B2SOriginalMixedActualSpan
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

#check (B.actual_mixed_kernel_span_at_height : ∀ {s : ℝ}, s ∈ Ioo B.cp B.cq →
    ∀ z ∈ oldHeightKernel S (X.gamma (B.plaqueTime s)),
      ∃ l ∈ oldHeightKernel S (X.gamma (B.plaqueTime s)),
      ∃ r ∈ oldHeightKernel S (X.gamma (B.plaqueTime s)),
        (mixedDifferential B (X.gamma (B.plaqueTime s)) l).1 = 0 ∧
        (mixedDifferential B (X.gamma (B.plaqueTime s)) r).2 = 0 ∧ l + r = z)

#check (B.actual_mixed_injective_on_heightKernel : ∀ {x : W U},
  x ∈ B.domain → x ∈ range X.gamma → InjOn (mixedDifferential B x) (oldHeightKernel S x))

end

open Lean Elab Command
run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let owned := #[`B2SOriginalRecenterMixedGerms,
    `B2SOriginalRecenterMixedDifferentials, `B2SOriginalMixedActualSpan]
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
      (`B2SOriginalRecenterTrajectories, ``OriginalCommonRegularTube.recenter_original_plaques),
      (`B2SOriginalRecenterTransverse, ``OriginalCommonRegularTube.recenter_transverse),
      (`B2SOriginalStablePlaqueAdmissions, ``originalLowerCut_mem_nativeBall),
      (`B2SOriginalStablePlaqueAdmissions, ``originalUpperCut_mem_nativeBall),
      (`B2SOriginalStablePlaqueReads, ``lowerTube_negPart_zero_of_tendsto),
      (`B2SOriginalStablePlaqueReads, ``upperTube_posPart_zero_of_tendsto),
      (`B2SOriginalMixedFlow, ``originalProjection_crossing),
      (`B2SOriginalMixedSpan, ``OriginalCommonRegularTube.mixed_injective_of_kernel_span),
      (`B2SCommonRegularRead, ``OriginalCommonRegularTube.both_reads_smooth),
      (`B2SCollarCrossingOrbit, ``crossing_height_strictAnti),
      (`NativeFieldModelTransport, ``modelChange),
      (`Mathlib.Geometry.Manifold.LocalDiffeomorph, ``Diffeomorph.mfderivToContinuousLinearEquiv)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  for m in #[`DifferentialGeometry.Topology.Morse.Cancellation.Crossing.CrossFieldBand,
      `DifferentialGeometry.Topology.Morse.Cancellation.Crossing.CrossFieldLift] do
    if (env.getModuleIdx? m).isSome then throwError "Reference cancellation import {m}"
  logInfo m!"B2S_ORIGINAL_MIXED_ACTUAL_SPAN_PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

end Poincare4D.B2S
