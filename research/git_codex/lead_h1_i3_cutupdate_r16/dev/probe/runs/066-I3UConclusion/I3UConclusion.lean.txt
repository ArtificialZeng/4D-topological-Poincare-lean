import I3UInteriorRebase
import I3ULinkedRouting

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem linkedHalfCutUpdate_of_halfToInteriorBridge (R : OriginalRealization U)
    (h : HalfToInteriorBridgeLeaf R) : LinkedHalfCutUpdateLeaf R :=
  linkedHalfCutUpdate_of_bridge_and_interior R h (linkedInteriorCutUpdateLeaf_holds R)

theorem i3GeometryW_of_linked_bridge (R : OriginalRealization U)
    (hCollars : DisjointAnchoredCollarsLeaf R) (hFinite : AnchoredContourFinitenessLeaf R)
    (hSelect : InnermostExchangeSelectionLeaf R) (hHalf : HalfToInteriorBridgeLeaf R) :
    i3GeometryW R :=
  i3GeometryW_of_terminalRouting R
    (finitePresentation_of_loopPresentation R (finiteLoopPresentationLeaf_holds R))
    (terminalRouting_of_linked_cut_updates R hCollars hFinite hSelect
      (linkedInteriorCutUpdateLeaf_holds R) (linkedHalfCutUpdate_of_halfToInteriorBridge R hHalf))
    interiorTwoBatchEffectLeaf_holds

end Poincare4D.H1.Handle.I3U
