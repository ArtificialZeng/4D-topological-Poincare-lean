import B2SCollarRebase
import B2SGermLimitExample
import Lean

set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {Z : RelTriad U} {D : BoundaryData Z} {S T : MorseState D}
  {C : NativePair S} (X : OneCrossing C)

#check (changes_germs_off_support (S := S) (T := T) :
  Changes S T → ∃ K : Set (W U), InteriorSupport Z D K ∧
    IsOpen Kᶜ ∧ D.N ⊆ Kᶜ ∧ ∀ x ∈ Kᶜ, T.f =ᶠ[𝓝 x] S.f)

#check (fixed_tangentMap_on_closure (S := S) (T := T) :
  EqOn (tangentMap nativeModel 𝓘(ℝ,ℝ) T.f) (tangentMap nativeModel 𝓘(ℝ,ℝ) S.f)
    (Bundle.TotalSpace.proj ⁻¹' closure D.N))

#check (critical_changes_compact_separated (S := S) (T := T) :
  IsCompact ((Crit T \ Crit S) ∪ (Crit S \ Crit T)) ∧
    Disjoint ((Crit T \ Crit S) ∪ (Crit S \ Crit T)) (closure D.N))

#check (no_pairRemoval_of_closure C :
  (C.p ∈ closure D.N ∨ C.q ∈ closure D.N) →
  ¬ ∃ T : MorseState D, Changes S T ∧ Crit T = Crit S \ {C.p,C.q} ∧
    (∀ x ∈ Crit T, Index T x = Index S x))

#check (not_b2s7_of_protected_crossing C X :
  (C.p ∈ closure D.N ∨ C.q ∈ closure D.N) → ¬ B2S7 D)

#check (cancellationRoom_of_compact (Z := Z) (D := D) :
  ∀ {K : Set (W U)}, IsCompact K →
    K ⊆ interior Z.carrier \ closure D.N →
    (∀ x ∈ K, nativeModel.IsInteriorPoint x) →
    ∃ O : Set (W U), IsOpen O ∧ K ⊆ O ∧ IsCompact (closure O) ∧
      closure O ⊆ (interior Z.carrier \ closure D.N) ∩ {x | nativeModel.IsInteriorPoint x})

#check (crossing_closure_range X : closure (range X.gamma) = range X.gamma ∪ {C.p,C.q})
#check (crossing_height_strictAnti X : StrictAnti (S.f ∘ X.gamma))

#check (expandedCollarCounterexample_holds X :
  ∃ (D' : BoundaryData Z) (S' : MorseState D') (C' : NativePair S') (X' : OneCrossing C'),
    D'.N = D.N ∪ (interior Z.carrier ∩ (closure (range X.gamma) ∪ Crit S)ᶜ) ∧
    D'.base = S.f ∧ (∀ x, D'.Vref x = S.V x) ∧
    S'.f = S.f ∧ (∀ x, S'.V x = S.V x) ∧ Crit S' = Crit S ∧
    C'.p = C.p ∧ C'.q = C.q ∧ C'.a = C.a ∧ C'.b = C.b ∧
    HEq C'.strip C.strip ∧ HEq C'.flow C.flow ∧ X'.gamma = X.gamma ∧
    C'.tube = closure (range X.gamma) ∧ C.p ∈ closure D'.N ∧ ¬ B2S7 D')

example (A : Set (W U)) (hA : IsClosed A) (p : W U) (hp : p ∈ Z.carrier)
    (hc : IsCriticalPointAt nativeModel S.f p) :
    (rebasedMorseState S A hA).chart p hp hc = S.chart p hp hc := rfl

end Poincare4D.B2S

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mut owned := #[]
  for mod in #[`B2SFixedCollarTarget, `B2SFixedCollar, `B2SCollarCrossingOrbit,
      `B2SCollarApproach, `B2SCollarRebase, `B2SGermLimitExample] do
    let some idx := env.header.moduleNames.idxOf? mod | throwError "Missing proof module {mod}"
    owned := owned ++ env.header.moduleData[idx]!.constNames
  let ns := `Poincare4D.B2S
  let flow := `Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow
  let pinned := #[
    (ns ++ `BoundaryData, `B2SData), (ns ++ `MorseState, `B2SData), (ns ++ `Changes, `B2SData),
    (ns ++ `NativePair, `B2SData), (ns ++ `OneCrossing, `B2SStatements), (ns ++ `B2S7, `B2SStatements),
    (flow ++ `flow_crit, `NativeGradientFlowLaws), (flow ++ `f_flow_antitone, `NativeGradientFlowLaws),
    (flow ++ `hasDerivAt_f_flow, `NativeGradientFlowLaws),
    (ns ++ `not_b2s7_of_protected_crossing, `B2SFixedCollar),
    (ns ++ `crossing_height_strictAnti, `B2SCollarCrossingOrbit),
    (ns ++ `lower_mem_closure_regular_off_orbit, `B2SCollarApproach),
    (ns ++ `expandedCollarCounterexample_holds, `B2SCollarRebase)]
  for (n, mod) in pinned do
    let some idx := env.getModuleIdxFor? n | throwError "Missing supplier {n}"
    unless env.header.moduleNames[idx.toNat]! == mod do
      throwError "Wrong source for {n}, expected {mod}"
  let direct := #[
    (ns ++ `crit_iff_on_closure, #[ns ++ `fixed_tangentMap_on_closure]),
    (ns ++ `expandedCollarCounterexample_holds,
      #[ns ++ `not_b2s7_of_protected_crossing, ns ++ `rebasedOneCrossing,
        ns ++ `lower_mem_closure_regular_off_orbit]),
    (ns ++ `crossing_height_strictAnti, #[flow ++ `f_flow_antitone, flow ++ `hasDerivAt_f_flow])]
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
    logInfo m!"{n}: {axioms}"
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
        for rule in v.rules do pending := pending ++ rule.rhs.getUsedConstants
      | _ => pure ()
  for (n, _) in pinned do
    unless seen.contains n do throwError "Missing required dependency {n}"
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toArray}"
  logInfo m!"B2S_FIXED_COLLAR_AUDIT_PASS owned={owned.size} closure={seen.size} axioms={axioms.toArray}"
