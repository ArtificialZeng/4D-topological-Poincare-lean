import I3CExchangeCloseBoundary
import I3CActualInteriorExchange
import I3CExchangeClearance
import I3CInteriorCutWitness
import I3CActualInteriorWindow
import Lean

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

example (R : OriginalRealization U) :
    DGPInitialExchangeStateLeaf R → DecreasingExchangeMovesLeaf R → i3GeometryW R :=
  i3GeometryW_of_initial_exchange_state_and_decreasing_moves R

example (R : OriginalRealization U) :
    DisjointAnchoredCollarsLeaf R → AnchoredContourFinitenessLeaf R →
    InnermostExchangeSelectionLeaf R → InteriorCutUpdateLeaf R → HalfCutUpdateLeaf R →
    i3GeometryW R := i3GeometryW_of_collars_and_cut_updates R

example (R : OriginalRealization U) :
    DisjointAnchoredBoundariesLeaf R → AnchoredContourLocalChartsLeaf R →
    InnermostExchangeSelectionLeaf R → InteriorCutUpdateLeaf R → HalfCutUpdateLeaf R →
    i3GeometryW R := i3GeometryW_of_disjoint_boundaries_local_charts_and_cut_updates R

example (R : OriginalRealization U) : DGPExchangeRoutingLeaf R → AdmittedExchangeRoutingLeaf R :=
  admitted_exchange_routing_of_dgp R

example (R : OriginalRealization U) :
    DisjointAnchoredBoundariesLeaf R → AnchoredContourLocalChartsLeaf R →
    BoundaryEncounterSelectionLeaf R → InteriorCutUpdateLeaf R → HalfCutUpdateLeaf R →
    AdmittedExchangeRoutingLeaf R := admitted_exchange_routing_of_boundary_selection_and_cut_updates R

example (R : OriginalRealization U) :
    DisjointAnchoredBoundariesLeaf R → AnchoredContourLocalChartsLeaf R →
    BoundaryEncounterSelectionLeaf R → InteriorCutUpdateLeaf R → HalfCutUpdateLeaf R →
    i3GeometryW R := i3GeometryW_of_boundary_selection_and_cut_updates R

example : DGP.DiskGeneralPosition U := DGP.diskGeneralPosition_holds

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owners : Array (Name × Name) := #[
    (``i3GeometryW, `H1HandleTargetR2),
    (``AdmittedCollar, `I3CStatements),
    (``InteriorDiskRequest, `I3CStatements),
    (``actual_admitted_collared_disk, `I3CAnchoredCollars),
    (``original_disks_produce_anchored_collars, `I3CAnchoredFamily),
    (``retained_anchored_batch_gives_relations, `I3CAnchoredRetention),
    (``interior_request_of_actual_circle_cut, `I3CInteriorCutRequest),
    (``BoundaryCut.supplies_half_index_one, `I3CExchangeSelection),
    (``InteriorExchange.result_nonempty, `I3CExchangeMoves),
    (``HalfExchange.result_nonempty, `I3CExchangeMoves),
    (``schedule_decreasing_exchanges, `I3CExchangeScheduler),
    (``DGPInitialExchangeStateLeaf, `I3CExchangeRoute),
    (``DecreasingExchangeMovesLeaf, `I3CExchangeRoute),
    (``InnermostExchangeSelectionLeaf, `I3CExchangeSelection),
    (``InteriorCutUpdateLeaf, `I3CExchangeSelection),
    (``HalfCutUpdateLeaf, `I3CExchangeSelection),
    (``DisjointAnchoredBoundariesLeaf, `I3CCollarSeparation),
    (``AnchoredContourFinitenessLeaf, `I3CExchangeClose),
    (``i3GeometryW_of_collars_and_cut_updates, `I3CExchangeClose),
    (``AnchoredContourLocalChartsLeaf, `I3CContourCompact),
    (``interior_exchange_of_actual_circle_cut, `I3CActualInteriorExchange),
    (``cut_witness_produces_interior_request, `I3CInteriorCutWitness),
    (``cut_witness_has_literal_exchange_result, `I3CInteriorCutWitness),
    (``exchange_frontier_on_isolated_disks, `I3CExchangeClearance),
    (``actual_interior_cut_safe_neighborhood, `I3CInteriorSafeSide),
    (``isolated_exchange_of_actual_interior_cut, `I3CActualInteriorWindow),
    (``BoundaryEncounterSelectionLeaf, `I3CInnermostCircle),
    (``innermost_circle_of_finite_interior_contours, `I3CInnermostCircle),
    (``i3GeometryW_of_disjoint_boundaries_local_charts_and_cut_updates, `I3CExchangeFinish),
    (``admitted_exchange_routing_of_boundary_selection_and_cut_updates, `I3CExchangeCloseBoundary),
    (``i3GeometryW_of_boundary_selection_and_cut_updates, `I3CExchangeCloseBoundary)]
  for (n, m) in owners do
    let some c := env.find? n | throwError "Missing declaration {n}"
    let some i := env.getModuleIdxFor? c.name | throwError "Declaration has no owner: {n}"
    unless env.header.moduleNames[i.toNat]! == m do throwError "Unexpected owner for {n}"
  let arcs : Array (Name × Array Name) := #[
    (``actual_admitted_collared_disk, #[``actual_admitted_annulus_of_prepared_pair]),
    (``original_disks_produce_anchored_collars, #[``original_disks_admit_regular_collars]),
    (``original_disks_admit_regular_collars, #[``actual_admitted_collared_disk]),
    (``retained_anchored_batch_gives_relations, #[``retained_anchored_square]),
    (``BoundaryCut.supplies_half_index_one, #[``half_exchange_of_interval_on_side]),
    (``interior_request_of_actual_circle_cut, #[``smooth_interior_request_of_actual_circle_cut]),
    (``interior_exchange_of_actual_circle_cut, #[``smooth_interior_request_of_actual_circle_cut]),
    (``InteriorExchange.frontier_on_isolated_disks, #[``exchange_frontier_on_isolated_disks]),
    (``isolated_exchange_of_actual_interior_cut, #[``actual_interior_cut_safe_neighborhood,
      ``interior_exchange_of_actual_circle_cut, ``exists_isolated_exchange_window,
      ``InteriorExchange.frontier_on_isolated_disks]),
    (``cut_witness_produces_interior_request, #[``interior_request_of_actual_circle_cut]),
    (``cut_witness_has_literal_exchange_result,
      #[``interior_exchange_of_actual_circle_cut, ``InteriorExchange.result_nonempty]),
    (``i3GeometryW_of_disjoint_boundaries_local_charts_and_cut_updates,
      #[``i3GeometryW_of_collars_and_cut_updates, ``disjoint_anchored_collars_of_disjoint_boundaries,
        ``anchored_contour_finiteness_of_local_charts]),
    (``schedule_decreasing_exchanges, #[``half_then_interior_step]),
    (``innermost_exchange_selection_of_boundary_encounters,
      #[``innermost_circle_of_finite_interior_contours]),
    (``dgp_exchange_routing_of_boundary_selection_and_cut_updates,
      #[``dgp_exchange_routing_of_collars_and_cut_updates, ``innermost_exchange_selection_of_boundary_encounters]),
    (``admitted_exchange_routing_of_boundary_selection_and_cut_updates,
      #[``dgp_exchange_routing_of_boundary_selection_and_cut_updates, ``admitted_exchange_routing_of_dgp]),
    (``i3GeometryW_of_boundary_selection_and_cut_updates,
      #[``i3GeometryW_of_disjoint_boundaries_local_charts_and_cut_updates,
        ``innermost_exchange_selection_of_boundary_encounters]),
    (``dgp_exchange_routing_of_initial_state_and_moves,
      #[``schedule_decreasing_exchanges, ``exchange_state_settled_of_zero]),
    (``admitted_exchange_routing_of_dgp, #[``DGP.diskGeneralPosition_holds]),
    (``initial_exchange_state_of_collars_and_finite_contours,
      #[``embedded_batch_of_disjoint_anchored_collars, ``AnchoredEmbeddedBatch.exchangeGeometry]),
    (``AnchoredEmbeddedBatch.exchangeGeometry, #[``retained_anchored_batch_gives_relations]),
    (``decreasing_moves_of_selection_and_cut_updates, #[``interior_request_of_actual_circle_cut]),
    (``i3GeometryW_of_collars_and_cut_updates,
      #[``DGP.diskGeneralPosition_holds, ``dgp_exchange_routing_of_collars_and_cut_updates,
        ``i3GeometryW_of_terminalRouting])]
  for (n, deps) in arcs do
    let some v := (env.find? n).bind (·.value? (allowOpaque := true))
      | throwError "Missing proof body for {n}"
    for d in deps do
      unless (env.find? d).isSome do throwError "Missing dependency declaration {d}"
      unless v.getUsedConstants.contains d do throwError "Missing proof dependency {n} → {d}"

  let mut roots : Array Name := #[]
  for m in #[`I3CArcScalar, `I3CArcStability, `I3CArcCompact, `I3CArcLevel,
    `I3CArcRegularize, `I3CUpperCrossings, `I3CShellRegular, `I3CMarkedBoundaryRegular,
    `I3CAnchoredCollars, `I3CAnchoredFamily, `I3CAnchoredRetention, `I3CCollarSeparation,
    `I3CCutRadial, `I3CInteriorCutContract, `I3CInteriorCutRequest,
    `I3CHalfArcSite, `I3CExchangeMoves, `I3CExchangeScheduler, `I3CExchangeState,
    `I3CExchangeRoute, `I3CExchangeSelection, `I3CExchangeClose,
    `I3CContourCompact, `I3CExchangeFinish, `I3CActualInteriorExchange, `I3CExchangeClearance, `I3CInteriorCutWitness,
    `I3CInteriorSafeSide, `I3CActualInteriorWindow, `I3CInnermostCircle, `I3CExchangeCloseBoundary] do
    let some i := env.getModuleIdx? m | throwError "Missing owned module {m}"
    let some data := env.header.moduleData[i.toNat]? | throwError "Missing module data for {m}"
    unless !data.constNames.isEmpty do throwError "Empty module {m}"
    for n in data.constNames do
      let some c := env.find? n | throwError "Missing owned declaration {n}"
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some i.toNat do
        throwError "Unowned declaration {n} in {m}"
      if c.isAxiom || c.isUnsafe || c.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Rejected owned declaration {n}"
      roots := roots.push n
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let runtime := #[
    (`Lean.Name.anonymous,`Lean.Name.anonymous._override),
    (`Lean.Name.str,`Lean.Name.str._override),
    (`Lean.Name.num,`Lean.Name.num._override),
    (`Lean.Name.casesOn,`Lean.Name.casesOn._override),
    (`Nat.repr,`Nat.reprFast),
    (`List.attachWith, Name.str (Name.str (Name.num `_private.Init.Data.List.Attach 0) "List") "attachWithImpl"),
    (`Array.foldlM,`Array.foldlMUnsafe)]
  let mut overrides : Array (Name × Name) := #[]
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut pending := roots
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some c := env.find? n | throwError "Unresolved closure declaration {n}"
      if c.isUnsafe || c.isPartial then throwError "Rejected closure declaration {n}"
      if let some impl := Lean.Compiler.getImplementedBy? env n then
        let some i := env.getModuleIdxFor? n | throwError "Unowned implementation {n}"
        unless runtime.contains (n, impl) && env.header.moduleNames[i.toNat]!.toString.startsWith "Init." do
          throwError "Unexpected implementation override {n} → {impl}"
        overrides := overrides.push (n, impl)
      if c.isAxiom then
        unless allowed.contains n do throwError "Nonstandard axiom {n}"
        axioms := axioms.insert n
      let values := match c with
        | .thmInfo info => #[info.value]
        | .defnInfo info => #[info.value]
        | .opaqueInfo info => #[info.value]
        | .recInfo info => info.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match c with
        | .inductInfo info => info.all ++ info.ctors
        | .ctorInfo info => [info.induct]
        | .recInfo info => info.all ++ info.rules.map RecursorRule.ctor
        | _ => []
      for d in structural do
        unless seen.contains d do pending := pending.push d
      for e in values.push c.type do
        for d in e.getUsedConstants do
          unless seen.contains d do pending := pending.push d
  for (n, impl) in overrides do
    if seen.contains impl then throwError "Runtime override {impl} in proof closure of {n}"
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toList}"
  logInfo m!"I3 audit checked {roots.size} declarations and {seen.size} transitive constants"

end Poincare4D.H1.Handle.I3C
