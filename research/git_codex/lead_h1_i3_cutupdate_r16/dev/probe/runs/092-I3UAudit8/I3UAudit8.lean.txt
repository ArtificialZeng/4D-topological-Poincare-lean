import I3UAudit
import I3UHalfBridgeObstruction
import I3UEncounterInvariant
import I3ULinkedLeaves
import I3UActualLinkedInitial

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 0

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open Lean Elab Command in
run_cmd do
  liftTermElabM do
    let expect (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let e ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      if e.hasMVar then throwError "Unresolved type for {n}"
      let ci ← getConstInfo n
      unless ← Meta.withTransparency .all (Meta.isDefEq ci.type e) do
        throwError "Exact type mismatch for {n}: {ci.type} versus {e}"
    expect ``i3GeometryW_of_linked_leaves (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        AnchoredBoundaryExtensionLeaf R → LinkedBoundaryEncounterSelectionLeaf R →
        LinkedHalfCutUpdateLeaf R → i3GeometryW R))
    expect ``terminalRouting_of_linked_leaves (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        AnchoredBoundaryExtensionLeaf R → LinkedBoundaryEncounterSelectionLeaf R →
        LinkedHalfCutUpdateLeaf R → TerminalRouting R))
    expect ``linked_boundary_encounter_of_unlinked (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        BoundaryEncounterSelectionLeaf R → LinkedBoundaryEncounterSelectionLeaf R))
    expect ``half_bridge_conflicts_with_opposite_side_obstruction (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U)
        (m b n : ℕ) {X : Set (W U)} {N : NeatFrontier U X} [PathConnectedSpace X]
        {Z : Type} [TopologicalSpace Z] (S : ExchangeState (H1.band R m b) n N),
        ExchangeGeometry.MarkedReads S.geometry → S.complexity = 1 →
        ∀ C : BoundaryCut S.geometry,
          (S.geometry.presentation.mark C.i).side = .bottom →
          (∀ t ∈ Set.Ioo C.a C.d, (S.geometry.boundary C.i).upper t ∉ X) →
          SideLoopDetector X .bottom Z → SidePart .top X → ¬ HalfToInteriorBridgeLeaf R))
    expect ``original_singleton_produces_initial_linked_state (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {R : OriginalRealization U}
        {m b n : ℕ} {X : Set (W U)} {N : NeatFrontier U X} {A : Presentation X},
        OriginalDisks R m b A → A.count = 1 → InvUpTo 2 n X →
          ∃ S : ExchangeState (H1.band R m b) n N,
            S.geometry.presentation = A ∧ S.geometry.presentation.count = 1 ∧
              ExchangeGeometry.MarkedReads S.geometry))
  liftIO <| IO.println "I3U_AUDIT8_TYPES PASS"

  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut modules : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if m.toString.startsWith "I3U" then
      modules := modules + 1
      for n in env.header.moduleData[i]!.constNames do
        let some ci := env.find? n | throwError "Unknown declaration {n} from {m}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (n.toString.endsWith "_unsafe_rec") ||
            (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Forbidden declaration {n} from {m}"
        roots := roots.push n
  if roots.isEmpty then throwError "No owned declarations"
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut pending := roots.toList
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  for _ in [:8_000_000] do
    match pending with
    | [] => break
    | n :: rest =>
      pending := rest
      unless seen.contains n do
        let some ci := env.find? n | throwError "Unknown proof dependency {n}"
        seen := seen.insert n
        pending := ci.type.getUsedConstants.toList ++ pending
        if let some value := ci.value? (allowOpaque := true) then
          pending := value.getUsedConstants.toList ++ pending
        match ci with
        | .inductInfo j => pending := j.all ++ j.ctors ++ pending
        | .ctorInfo j => pending := j.induct :: pending
        | .recInfo j =>
          pending := j.all ++ pending
          for rule in j.rules do
            pending := rule.ctor :: (rule.rhs.getUsedConstants.toList ++ pending)
        | .axiomInfo _ =>
          unless allowed.contains n do throwError "Nonstandard axiom {n}"
          axioms := axioms.insert n
        | _ => pure ()
  unless pending.isEmpty do throwError "Closure walk exhausted its fuel"
  for n in #[``DGP.diskGeneralPosition_holds,
      ``DifferentialGeometry.Topology.PlanarJordan.smooth_schoenflies,
      ``half_bridge_conflicts_with_opposite_side_obstruction,
      ``half_attach_has_two_side_obstructions,``two_side_obstructions_require_two_contours,
      ``boundary_encounter_at_iff_of_same_reads,``original_disks_produce_anchored_collars,
      ``anchoredContourFinitenessLeaf_holds,``linkedInteriorCutUpdateLeaf_holds,
      ``i3GeometryW_of_linked_leaves,``original_singleton_produces_initial_linked_state] do
    unless seen.contains n do throwError "Expected dependency absent: {n}"
  liftIO <| IO.println s!"I3U_AUDIT8_CLOSURE PASS: {modules} modules, {roots.size} roots, {seen.size} constants, {axioms.toArray}"

end Poincare4D.H1.Handle.I3U
