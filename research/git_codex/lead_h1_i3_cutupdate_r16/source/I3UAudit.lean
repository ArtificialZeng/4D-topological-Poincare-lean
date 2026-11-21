import I3UActualBand
import I3UBandLoopDetector
import I3UCylinderMoves
import I3UCylinderContour
import I3UHalfCurveTrack
import I3UHalfCount
import I3UConclusion
import Lean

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
    expect ``linkedInteriorCutUpdateLeaf_holds (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        LinkedInteriorCutUpdateLeaf R))
    expect ``interiorMarkedPresentationTransportLeaf_holds (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        InteriorMarkedPresentationTransportLeaf R))
    expect ``linkedHalfCutUpdate_of_bridge_and_interior (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        HalfToInteriorBridgeLeaf R → LinkedInteriorCutUpdateLeaf R → LinkedHalfCutUpdateLeaf R))
    expect ``terminalRouting_of_linked_cut_updates (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        DisjointAnchoredCollarsLeaf R → AnchoredContourFinitenessLeaf R →
        InnermostExchangeSelectionLeaf R → LinkedInteriorCutUpdateLeaf R →
        LinkedHalfCutUpdateLeaf R → TerminalRouting R))
    expect ``i3GeometryW_of_linked_bridge (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U),
        DisjointAnchoredCollarsLeaf R → AnchoredContourFinitenessLeaf R →
        InnermostExchangeSelectionLeaf R → HalfToInteriorBridgeLeaf R → i3GeometryW R))
    expect ``interior_cut_update_conflicts_with_band_obstruction (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U)
        (m b n : ℕ) {X : Set (W U)} {N : NeatFrontier U X}
        (S : ExchangeState (H1.band R m b) n N), S.complexity = 1 →
        ∀ (i : Fin S.geometry.presentation.count) (C : InteriorCutCircle N (S.geometry.disk i).read)
          (mode : Mode) (Q : InteriorDiskRequest (H1.band R m b) X N mode),
          Q.seed '' cutDisk = (S.geometry.disk i).read '' C.closedCut →
          BandSideObstruction (H1.band R m b) X → ¬ InteriorCutUpdateLeaf R))
    expect ``half_cut_update_conflicts_with_band_obstruction (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U)
        (m b n : ℕ) {X : Set (W U)} {N : NeatFrontier U X}
        (S : ExchangeState (H1.band R m b) n N), S.complexity = 1 →
        BoundaryCut S.geometry → BandSideObstruction (H1.band R m b) X → ¬ HalfCutUpdateLeaf R))
  liftIO <| IO.println "I3U_AUDIT_TYPES PASS"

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
  for n in #[``DGP.diskGeneralPosition_holds,``DGP.smooth_disk_by_finite_charts,
      ``DifferentialGeometry.Topology.PlanarJordan.smooth_schoenflies,
      ``I5X.twoDiskAdjunctionTarget_holds,``I5X.threeDiskAdjunctionTarget_holds,
      ``isolated_half_exchange,``unchanged_marked_reads_after_half,
      ``isolated_half_exchange_retains_curved_subarc,``cylinder_half_cut_nonvacuity,
      ``cylinder_cut_has_one_contour,``half_patch_contours_finite_and_le] do
    unless seen.contains n do throwError "Expected dependency absent: {n}"
  liftIO <| IO.println s!"I3U_AUDIT_CLOSURE PASS: {modules} modules, {roots.size} roots, {seen.size} constants, {axioms.toArray}"

end Poincare4D.H1.Handle.I3U
