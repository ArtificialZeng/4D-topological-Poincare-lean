import I3CExchangeFinish
import I3CInnermostCircle

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I3C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

theorem dgp_exchange_routing_of_boundary_selection_and_cut_updates
    (R : OriginalRealization U) (hBound : DisjointAnchoredBoundariesLeaf R)
    (hLocal : AnchoredContourLocalChartsLeaf R) (hSelect : BoundaryEncounterSelectionLeaf R)
    (hCircle : InteriorCutUpdateLeaf R) (hHalf : HalfCutUpdateLeaf R) : DGPExchangeRoutingLeaf R :=
  dgp_exchange_routing_of_collars_and_cut_updates R
    (disjoint_anchored_collars_of_disjoint_boundaries hBound)
    (anchored_contour_finiteness_of_local_charts R hLocal)
    (innermost_exchange_selection_of_boundary_encounters R hSelect) hCircle hHalf

theorem admitted_exchange_routing_of_boundary_selection_and_cut_updates
    (R : OriginalRealization U) (hBound : DisjointAnchoredBoundariesLeaf R)
    (hLocal : AnchoredContourLocalChartsLeaf R) (hSelect : BoundaryEncounterSelectionLeaf R)
    (hCircle : InteriorCutUpdateLeaf R) (hHalf : HalfCutUpdateLeaf R) : AdmittedExchangeRoutingLeaf R :=
  admitted_exchange_routing_of_dgp R
    (dgp_exchange_routing_of_boundary_selection_and_cut_updates R hBound hLocal hSelect hCircle hHalf)

theorem i3GeometryW_of_boundary_selection_and_cut_updates
    (R : OriginalRealization U) (hBound : DisjointAnchoredBoundariesLeaf R)
    (hLocal : AnchoredContourLocalChartsLeaf R) (hSelect : BoundaryEncounterSelectionLeaf R)
    (hCircle : InteriorCutUpdateLeaf R) (hHalf : HalfCutUpdateLeaf R) : i3GeometryW R :=
  i3GeometryW_of_disjoint_boundaries_local_charts_and_cut_updates R hBound hLocal
    (innermost_exchange_selection_of_boundary_encounters R hSelect) hCircle hHalf

end Poincare4D.H1.Handle.I3C
