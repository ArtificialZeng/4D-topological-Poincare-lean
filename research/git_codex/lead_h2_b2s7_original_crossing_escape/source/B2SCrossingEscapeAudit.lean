import B2SCrossingEscapeConsumer
import Lean

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

variable (X : OneCrossing C) {x : W U} (hx : S.f x ∈ Icc C.a C.b)
  (hout : x ∉ closure (range X.gamma))
  (hclear : closure (range X.gamma) ⊆ interior Z.carrier \ closure D.N)

#check (originalCrossingEscape_holds X x hx hout :
  (∃ t : ℝ, 0 < t ∧ S.f (C.flow.flow t x) < C.a) ∨
  (∃ t : ℝ, t < 0 ∧ C.b < S.f (C.flow.flow t x)))
#check (original_trapped_iff_closedOrbit X x :
  (∀ t : ℝ, S.f (C.flow.flow t x) ∈ Icc C.a C.b) ↔
    x ∈ closure (range X.gamma))
#check (original_noReturn_safeRoom X hclear :
  ∃ V : Set (W U), IsOpen V ∧ closure (range X.gamma) ⊆ V ∧
    IsCompact (closure V) ∧
    closure V ⊆ (interior Z.carrier \ closure D.N) ∩ S.f ⁻¹' Icc C.a C.b ∧
    ∀ y ∈ V, ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      C.flow.flow s y ∉ (interior Z.carrier \ closure D.N) ∩ S.f ⁻¹' Icc C.a C.b →
      C.flow.flow t y ∉ V)
#check @localized_original_escape_noReturn

example : ∀ t : ℝ, S.f (C.flow.flow t C.p) ∈ Icc C.a C.b :=
  (original_trapped_iff_closedOrbit X C.p).2 (by rw [crossing_closure_range X]; simp)

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut owned := #[]
  for mod in #[`B2SCrossingEscapeTarget, `B2SCrossingEscape, `B2SCrossingNoReturn,
      `B2SCrossingEscapeConsumer] do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing proof module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  let ns := `Poincare4D.B2S
  let nat := `Poincare4D.NativeRelativeCriticalSwap
  let flow := nat ++ `RelativeGradientFlow
  let ly := nat ++ `FlowCompactLyapunov
  let slab := nat ++ `NativeCompactGradientSlab.isCompact_heightSlab
  let escape := ns ++ `originalCrossingEscape_holds
  let nr := ns ++ `originalCrossingNoReturn_holds
  let localize := ns ++ `originalTwoChartLocalization_holds
  let pinned := #[
    (ns ++ `NativePair, `B2SData), (ns ++ `OneCrossing, `B2SStatements),
    (ns ++ `OneCrossing.unique, `B2SStatements),
    (ns ++ `crossing_closure_range, `B2SCollarCrossingOrbit),
    (ns ++ `crossing_flow_image_closure, `B2SSweptClearance),
    (localize, `B2STwoChartLocalization),
    (slab, `NativeCompactGradientSlab),
    (flow ++ `f_flow_antitone, `NativeGradientFlowLaws),
    (flow ++ `hasDerivAt_f_flow, `NativeGradientFlowLaws),
    (ly ++ `exists_pos_lt_of_hasDerivAt_pos, `FlowCompactLyapunov),
    (ly ++ `exists_pos_gt_of_hasDerivAt_neg, `FlowCompactLyapunov),
    (ly ++ `tendsto_add_atTop, `FlowCompactLyapunov),
    (`omegaLimit, `Mathlib.Dynamics.OmegaLimit),
    (`Flow.isInvariant_omegaLimit, `Mathlib.Dynamics.OmegaLimit)]
  for (n, mod) in pinned do
    let some idx := env.getModuleIdxFor? n | throwError "Missing supplier {n}"
    unless env.header.moduleNames[idx.toNat]! == mod do
      throwError "Wrong source for {n}, expected {mod}"
  let direct := #[
    (ns ++ `originalBand_compact, #[slab]),
    (ns ++ `original_trapped_limits, #[ns ++ `originalBand_compact,
      flow ++ `f_flow_antitone, `mem_omegaLimit_singleton_iff_mapClusterPt,
      `IsCompact.tendsto_nhds_of_unique_mapClusterPt]),
    (escape, #[ns ++ `original_trapped_limits, ns ++ `OneCrossing.unique]),
    (ns ++ `localized_original_escape_noReturn, #[localize, escape, nr])]
  for (n, deps) in direct do
    let some (.thmInfo ci) := env.find? n | throwError "Missing exact theorem {n}"
    for dep in deps do
      unless ci.value.getUsedConstants.contains dep do throwError "{n} does not directly use {dep}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden owned declaration {n}"
    let axioms ← collectAxioms n
    unless axioms.all allowed.contains do throwError "Forbidden transitive axioms for {n}: {axioms}"
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Missing dependency {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Forbidden safety flag in dependency {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Forbidden axiom in closure {n}"
        axioms := axioms.insert n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for rule in v.rules do
          pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  for (n, _) in pinned do
    unless seen.contains n do throwError "Missing required dependency {n}"
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toArray}"
  logInfo m!"B2S_CROSSING_ESCAPE_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.toArray}"
