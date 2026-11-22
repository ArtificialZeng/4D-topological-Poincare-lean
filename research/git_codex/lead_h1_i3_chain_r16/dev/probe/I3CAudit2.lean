import I3CContinuation
import I3CInteriorSiteChart
import I3CMarkedInteriorPush
import I3CActualDiskPreparation
import I3CFrontierRegularRead
import I3CFiniteDiskCharts
import GPLGlobalResult
import GPLAvoidance
import GPLSupported
import GPLDisk
import I3CBatchRefine
import Lean

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

example (R : OriginalRealization U) :
    i3GeometryW R = improvementGeometry R 2 (seqProg (stepW i3Allowed)) := rfl

example (R : OriginalRealization U) : FiniteLoopPresentationLeaf R :=
  finiteLoopPresentationLeaf_holds R

example (R : OriginalRealization U) : FinitePresentationLeaf R :=
  finitePresentation_of_loopPresentation R (finiteLoopPresentationLeaf_holds R)

example (R : OriginalRealization U) :
    MarkedRelativeGeneralPosition U → AdmittedInteriorGeneralPosition U →
      AdmittedExchangeRoutingLeaf R → i3GeometryW R :=
  i3GeometryW_of_remaining_three_leaves R

example : MarkedAnnulusLeaf U := markedAnnulusLeaf_holds

example : InteriorTwoBatchEffectLeaf U := interiorTwoBatchEffectLeaf_holds

#check Poincare4D.GPL.translationAvoidanceTarget_holds
#check Poincare4D.GPL.freeLoopAvoidanceTarget_holds
#check Poincare4D.GPL.supportedAvoidanceTarget_holds
#check Poincare4D.GPL.loopAvoidanceTarget_holds
#check Poincare4D.GPL.diskTransversalityTarget_holds
#check Poincare4D.GPL.Global.globalDiskTransversality_holds

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owners : Array (Name × Name) := #[
    (``i3GeometryW, `H1HandleTargetR2),
    (``HandleSiteR2, `H1HandleTargetR2),
    (``I3DiskSource.finite_original_side_disks_in_band, `H1I3DiskSource),
    (``H1I2.improveTargets_of_geometry, `H1I2Status),
    (``i3GeometryW_of_leaves, `I3CReduction),
    (``i3GeometryW_of_admitted_leaves, `I3CAdmitted),
    (``markedSurface_of_relativeGeneralPosition, `I3CGeometry),
    (``admittedInteriorSite_of_generalPosition, `I3CAdmitted),
    (``mixed_handleSiteR2_impossible, `I3CMixedObstruction),
    (``markedStripLeaf_holds, `I3CStrip),
    (``markedAnnulusLeaf_holds, `I3CStrip),
    (``I3MarkedAmbient.original_marked_ambient_extension, `I3CAmbientField),
    (``I3MarkedAmbient.original_marked_product_extension, `I3CDoubleField),
    (``interior_two_preserves_invUpTo_two, `I3CComponents),
    (``interiorTwoBatchEffect_of_corePathLift, `I3CCoreHomotopy),
    (``pathLift_star_open_cover, `I3COpenPath),
    (``ClosedTwoCell.old_path_surjective, `I3CClosedCellPaths),
    (``interiorCorePathLiftLeaf_holds, `I3CBatchConclusion),
    (``interiorTwoCore_piOne_surjective, `I3CBatchConclusion),
    (``interiorTwoBatchEffectLeaf_holds, `I3CBatchConclusion),
    (``finitePresentation_of_loopPresentation, `I3CLoopPresentation),
    (``i3GeometryW_of_loop_and_geometry_leaves, `I3CBatchConclusion),
    (``i3GeometryW_of_remaining_three_leaves, `I3CContinuation),
    (``finiteLoopPresentationLeaf_holds, `I3CFiniteLoopAssembly),
    (``actual_compactRelativeCover, `I3CHighSideMotion),
    (``actual_highSideMotion, `I3CHighSideMotion),
    (``word_of_open_segments, `I3CRelativeSubdivision),
    (``exists_small_scalar_regularPerturb, `I3CScalarRegular),
    (``relative_disk_of_partialDiffeomorph, `I3CNativeChartDisk),
    (``admitted_interiorSite_of_native_chart, `I3CInteriorSiteChart),
    (``marked_filling_with_interior_read, `I3CMarkedInteriorPush),
    (``actual_collaredDiskFamily, `I3CActualDiskPreparation),
    (``paired_interiorEmbedding_refuted_by_originalDisks, `I3CActualDiskPreparation),
    (``levelMotion_near_disk_frontier, `I3CLevelMotion),
    (``relative_levelRead_on_open_disk, `I3CRelativeLevelRead),
    (``frontier_regular_read_of_regular_shell, `I3CFrontierRegularRead),
    (``finite_native_disk_charts, `I3CFiniteDiskCharts),
    (``I3A.collaredDisk_unconditional, `I3AMarkedStripGerm),
    (``paired_smoothDiskFamily_isEmpty, `I3CPairedObstruction),
    (``half_two_attach_preserves_invUpTo_two, `I3CHalfTwoAttach),
    (``half_attach_preserves_invUpTo_two_of_same_component, `I3CHalfTwoAttach),
    (``half_two_subtract_preserves_invUpTo_two, `I3CHalfTwoSubtract),
    (``half_subtract_preserves_invUpTo_two, `I3CHalfTwoSubtract),
    (``markedRelations_of_retained_originalDisks, `I3CRetainedDisks),
    (``i3_two_subtract_preserves_invUpTo_two_in_band, `I3CContinuation)]
  for (n, m) in owners do
    let some i := env.getModuleIdxFor? n | throwError "Declaration has no owner: {n}"
    unless env.header.moduleNames[i.toNat]! == m do
      throwError "Unexpected owner for {n}"
  let arcs : Array (Name × Array Name) := #[
    (``i3GeometryW_of_leaves, #[``i3GeometryW_of_terminalRouting]),
    (``i3GeometryW_of_terminalRouting, #[``originalDisks_in_band, ``terminal_step]),
    (``originalDisks_in_band, #[``I3DiskSource.finite_original_side_disks_in_band]),
    (``terminal_step, #[``coreUnion_subset_result, ``invUpTo_three_of_lift]),
    (``markedSurface_of_relativeGeneralPosition,
      #[``I3AttachingAnnulus.OriginalMarkedAnnulus.fill_original_marked_disk]),
    (``admittedInteriorSite_of_generalPosition, #[``interiorSite_of_disk_data]),
    (``mixed_handleSiteR2_impossible, #[``smooth_core_tangent_to_physical_side]),
    (``markedStripLeaf_holds, #[``I3RelativeNormal.original_marked_normal_field,
      ``doubleFlowRead_of_marked_field, ``DoubleFlowRead.markedStrip]),
    (``doubleFlowRead_of_marked_field, #[``I3MarkedAmbient.original_marked_product_extension,
      ``I3MarkedAmbient.uniform_short_height]),
    (``interiorTwoBatchEffect_of_corePathLift, #[``interior_two_preserves_invUpTo_two,
      ``batchPathLift_of_corePathLift]),
    (``ClosedTwoCell.old_path_surjective, #[``pathLift_star_open_cover,
      ``ClosedTwoCell.outer_retracts_to_old]),
    (``interiorCorePathLiftLeaf_holds, #[``site_closedTwoCell, ``ClosedTwoCell.old_path_surjective]),
    (``interiorTwoBatchEffectLeaf_holds, #[``interiorTwoBatchEffect_of_corePathLift,
      ``interiorCorePathLiftLeaf_holds]),
    (``i3GeometryW_of_loop_and_geometry_leaves, #[``finitePresentation_of_loopPresentation,
      ``i3GeometryW_of_geometry_leaves]),
    (``i3GeometryW_of_remaining_three_leaves, #[``finiteLoopPresentationLeaf_holds,
      ``i3GeometryW_of_loop_and_geometry_leaves]),
    (``finiteLoopPresentationLeaf_holds, #[``actual_compactRelativeCover, ``actual_highSideMotion,
      ``CompactRelativeCover.loopPresentation_of_cover]),
    (``CompactRelativeCover.loops_of_marked_cover, #[``word_of_open_segments,
      ``CompactRelativeCover.chosen_segment]),
    (``relative_disk_of_partialDiffeomorph, #[``relative_chart_embedding_of_local_disk_seed]),
    (``admitted_interiorSite_of_native_chart, #[``relative_disk_of_partialDiffeomorph,
      ``interiorSite_of_disk_data]),
    (``collaredDisk_of_controlled_side_homotopy, #[``I3A.collaredDisk_unconditional]),
    (``actual_collaredDiskFamily, #[``collaredDisk_of_controlled_side_homotopy]),
    (``paired_interiorEmbedding_refuted_by_originalDisks,
      #[``actual_collaredDiskFamily, ``paired_smoothDiskFamily_isEmpty]),
    (``actual_collaredDisk_interior_read, #[``marked_filling_with_interior_read]),
    (``levelMotion_near_disk_frontier, #[``hcCompactLevelCollarsTarget_holds]),
    (``relative_levelRead_on_open_disk, #[``exists_small_scalar_regularPerturb]),
    (``frontier_regular_read_of_regular_shell,
      #[``levelMotion_near_disk_frontier, ``relative_levelRead_on_open_disk]),
    (``half_two_attach_preserves_invUpTo_two,
      #[``half_attach_preserves_invUpTo_two_of_same_component]),
    (``half_two_subtract_preserves_invUpTo_two, #[``half_subtract_preserves_invUpTo_two]),
    (``interior_two_subtract_preserves_invUpTo_two_in_band, #[``I3A.inv2_subtract_twoHandle]),
    (``i3_two_subtract_preserves_invUpTo_two_in_band,
      #[``interior_two_subtract_preserves_invUpTo_two_in_band,
      ``half_two_subtract_preserves_invUpTo_two, ``mixed_handleSiteR2_impossible])]
  for (n, deps) in arcs do
    let some v := (env.find? n).bind (·.value? (allowOpaque := true))
      | throwError "Missing proof body for {n}"
    for d in deps do
      unless v.getUsedConstants.contains d do
        throwError "Missing proof dependency {n} → {d}"

  let mut roots : Array Name := #[]
  for m in #[`I3CStatements, `I3CReduction, `I3CGeometry, `I3CMixedObstruction, `I3CAdmitted,
    `I3CChartVectors, `I3CParameterIFT, `I3CLocalAmbientExtension, `I3CFieldGluing,
    `I3CAmbientField, `I3CDoubleField, `I3CShortHeight, `I3CCapLift, `I3CDoubleFlow,
    `I3CFlowRank, `I3CStrip, `I3CComponents, `I3CCoreHomotopy, `I3CBatchRefine, `I3COpenPath,
    `I3CDiskCover, `I3CDiskOverlap, `I3CRadialRetract, `I3CClosedCellPaths, `I3CLoopPresentation,
    `I3CBatchConclusion, `I3CPaired, `I3CPairedObstruction, `I3CChartParameters, `I3CChartJet,
    `I3CRelativeChart, `I3CScalarRegular, `I3CNativeChartDisk, `I3CLocalPathNull,
    `I3CCompactPathCover, `I3CAnchorWords, `I3CHighSideMotion, `I3CPatchWords,
    `I3CTransitionWords, `I3CRelativeSubdivision, `I3CFiniteLoopAssembly,
    `I3CRetainedDisks, `I3CHalfTwoAttach, `I3CHalfCocore, `I3CHalfTwoSubtract,
    `I3CContinuation, `I3CInteriorSiteChart, `I3CMarkedInteriorPush,
    `I3CActualDiskPreparation, `I3CLevelMotion, `I3CRelativeLevelRead,
    `I3CFrontierRegularRead, `I3CFiniteDiskCharts] do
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
  logInfo m!"I3C continuation audit passed; owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms i3GeometryW_of_remaining_three_leaves
#print axioms finiteLoopPresentationLeaf_holds
#print axioms admitted_interiorSite_of_native_chart
#print axioms marked_filling_with_interior_read
#print axioms frontier_regular_read_of_regular_shell
#print axioms finite_native_disk_charts
#print axioms relative_disk_of_partialDiffeomorph
#print axioms exists_small_scalar_regularPerturb
#print axioms paired_smoothDiskFamily_isEmpty
#print axioms half_two_attach_preserves_invUpTo_two
#print axioms half_two_subtract_preserves_invUpTo_two
#print axioms markedRelations_of_retained_originalDisks

end Poincare4D.H1.Handle.I3C
