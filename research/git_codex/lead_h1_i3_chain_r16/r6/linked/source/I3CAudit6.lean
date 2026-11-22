import DGPAtlasEmbedding
import DGPAtlasSmoothing
import DGPAttachFill
import DGPBadParameters
import DGPBasic
import DGPChartAvoidance
import DGPChartFamily
import DGPChartSmoothing
import DGPCompactCompare
import DGPComplex
import DGPConclusion
import DGPEmbeddedStability
import DGPFamilyEmbedding
import DGPFamilyRegular
import DGPFamilyUse
import DGPHalfFaceObstruction
import DGPI5
import DGPI5BoundaryWitness
import DGPI5CollarAssembly
import DGPI5Witness
import DGPInterior
import DGPJetStability
import DGPLevelFamily
import DGPLevelWindow
import DGPMarked
import DGPMotion
import DGPNativeAvoidance
import DGPNativeStability
import DGPNullAvoidance
import DGPRegularizeDisk
import DGPReparametrize
import DGPShellJets
import DGPStatements
import DGPWitness
import I3CActualDiskPreparation
import I3CActualInteriorCount
import I3CActualInteriorExchange
import I3CActualInteriorWindow
import I3CAdmitted
import I3CAmbientField
import I3CAnchorWords
import I3CAnchoredBoundaryExtension
import I3CAnchoredCollars
import I3CAnchoredFamily
import I3CAnchoredFeetBatch
import I3CAnchoredRetention
import I3CArcCompact
import I3CArcLevel
import I3CArcRegularize
import I3CArcScalar
import I3CArcStability
import I3CAudit
import I3CAudit2
import I3CAudit3
import I3CAudit4
import I3CBatchConclusion
import I3CBatchRefine
import I3CBoundaryImages
import I3CCapLift
import I3CChartJet
import I3CChartParameters
import I3CChartVectors
import I3CClosedCellPaths
import I3CCollarSeparation
import I3CCompactPathCover
import I3CComponents
import I3CContinuation
import I3CContourClosure
import I3CContourCompact
import I3CContourErasure
import I3CContourLocalCharts
import I3CCoreHomotopy
import I3CCutRadial
import I3CDiskCover
import I3CDiskGeneralPosition
import I3CDiskOverlap
import I3CDoubleField
import I3CDoubleFlow
import I3CExchangeClearance
import I3CExchangeClose
import I3CExchangeCloseBoundary
import I3CExchangeFinish
import I3CExchangeMoves
import I3CExchangeRoute
import I3CExchangeScheduler
import I3CExchangeSelection
import I3CExchangeState
import I3CFieldGluing
import I3CFiniteDiskCharts
import I3CFiniteLoopAssembly
import I3CFlowRank
import I3CFreshBoundaryFeet
import I3CFrontierRegularRead
import I3CGeometry
import I3CHalfArcSite
import I3CHalfCocore
import I3CHalfCutIsolation
import I3CHalfLevelChart
import I3CHalfTwoAttach
import I3CHalfTwoSubtract
import I3CHighSideMotion
import I3CInnermostCircle
import I3CInteriorCutContract
import I3CInteriorCutRequest
import I3CInteriorCutWitness
import I3CInteriorLevelChart
import I3CInteriorSafeSide
import I3CInteriorSiteChart
import I3CLevelMotion
import I3CLocalAmbientExtension
import I3CLocalPathNull
import I3CLoopPresentation
import I3CMarkedBoundaryRegular
import I3CMarkedInteriorPush
import I3CMixedCircleSelection
import I3CMixedObstruction
import I3CNativeChartDisk
import I3COpenPath
import I3CPaired
import I3CPairedObstruction
import I3CParameterIFT
import I3CPatchWords
import I3CRadialRetract
import I3CReduction
import I3CRelativeChart
import I3CRelativeLevelRead
import I3CRelativeSubdivision
import I3CRequestedInteriorExchange
import I3CRetainedDisks
import I3CScalarRegular
import I3CSeparateBoundaryArcs
import I3CSharedDGP
import I3CShellRegular
import I3CShortHeight
import I3CStatements
import I3CStrip
import I3CSupportedArcAvoidance
import I3CTransitionWords
import I3CUpperCrossings
import I3CUpperLevelChart
import I3CUpperPolarChart
import I3CUpperScalarExtension
import I3CConclusion6
import Lean.Util.CollectAxioms

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

example (R : OriginalRealization U) : AnchoredBoundaryExtensionLeaf R :=
  anchoredBoundaryExtensionLeaf_holds R

example (R : OriginalRealization U) : BoundaryEncounterSelectionLeaf R :=
  boundaryEncounterSelectionLeaf_holds R

example (R : OriginalRealization U) : I3U.LinkedBoundaryEncounterSelectionLeaf R :=
  linkedBoundaryEncounterSelectionLeaf_holds R

example (R : OriginalRealization U) : I3U.LinkedHalfCutUpdateLeaf R → i3GeometryW R :=
  i3GeometryW_of_linked_half_cut_update R

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[`I3CRelativeArcCell,`I3CRelativeArcAtlas,`I3CRelativeArcBuffer,`I3CRelativeArcNative,
    `I3CProjectedBoundaries,`I3CPreparedClearTips,`I3CFreshProjectedFeet,`I3CProjectionMotion,
    `I3CClearTipWindows,`I3CPhysicalRebase,`I3CClearLowerRead,`I3CClearLowerEmbedding,
    `I3CClearUpperRead,`I3CClearUpperEmbedding,`I3CClearUpperRegular,`I3CAnchoredExtension,
    `I3CSelectionTruth,`I3CUpperLevelExtension,`I3CPlanarArcCap,`I3CInnermostArcCap,
    `I3CMarkedContourScalar,`I3CDiskCenter,`I3CFoldDisk,`I3CReflectedRegularLevel,
    `I3CRegularCircleParameter,`I3CReflectedCircleRead,`I3CSublevelInterval,`I3CCircleSlice,
    `I3CActualContourArcs,`I3CContourArcOrder,`I3CContourArcSelection,`I3CBoundaryEncounter,`I3CLinkedReduction6,`I3CConclusion6]
  for m in modules do
    let some idx := env.getModuleIdx? m | throwError "Missing continuation module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data for {m}"
    unless !data.constNames.isEmpty do throwError "Empty continuation module {m}"
    for n in data.constNames do
      let some c := env.find? n | throwError "Missing declaration {n}"
      if c.isAxiom || c.isUnsafe || c.isPartial || n.toString.endsWith "_unsafe_rec" ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Rejected continuation declaration {n}"
  let roots : Array (Name × Array Name) := #[
    (``avoid_compact_periodic_level_region, #[``relative_level_cross_cell_step]),
    (``anchored_entry_avoiding_projected_boundaries, #[``full_lower_embedding_clear,
      ``full_upper_embedding_clear,``regular_upper_embedding_away]),
    (``anchoredBoundaryExtensionLeaf_holds, #[``anchored_entry_avoiding_projected_boundaries]),
    (``interior_counter_state_misses_boundary, #[``I3U.cut_contour_is_component]),
    (``half_counter_state_supplies_selection, #[]),
    (``actual_contour_component_arc, #[``actual_contour_tangential_derivative,
      ``regular_level_periodic_read,``circle_slice_component_arc]),
    (``boundaryEncounterSelectionLeaf_holds, #[``actual_crosscut_selection_of_boundary_arcs,
      ``innermost_circle_when_some_component_is_interior]),
    (``linkedBoundaryEncounterSelectionLeaf_holds, #[``boundaryEncounterSelectionLeaf_holds]),
    (``i3GeometryW_of_linked_half_cut_update, #[``i3GeometryW_of_linked_selection_and_half_update]),
    (``i3GeometryW_of_linked_selection_and_half_update, #[``I3U.i3GeometryW_of_linked_leaves]),
    (``original_disks_produce_anchored_collars, #[]),
    (``I3U.linked_initial_of_anchored_collars_and_finite_contours, #[])]
  for (n,deps) in roots do
    let some info := env.find? n | throwError "Missing audited declaration {n}"
    let some body := info.value? (allowOpaque := true) | throwError "Absent body for {n}"
    for d in deps do
      unless (env.find? d).isSome do throwError "Unknown dependency {d}"
      unless body.getUsedConstants.contains d do throwError "Missing edge {n} → {d}"
    for ax in (← Lean.collectAxioms n) do
      unless #[`propext,`Classical.choice,`Quot.sound].contains ax do
        throwError "Forbidden axiom {ax} in {n}"
  logInfo m!"I3 continuation 6 verified {modules.size} modules and {roots.size} proof roots"

end Poincare4D.H1.Handle.I3C
