import I3CAnchoredExtension
import I3ULinkedLeaves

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

/-- The adopted linked reduction with the actual boundary extension filled. -/
theorem i3GeometryW_of_linked_selection_and_half_update (R : OriginalRealization U)
    (hSelect : I3U.LinkedBoundaryEncounterSelectionLeaf R)
    (hHalf : I3U.LinkedHalfCutUpdateLeaf R) : i3GeometryW R :=
  I3U.i3GeometryW_of_linked_leaves R (anchoredBoundaryExtensionLeaf_holds R) hSelect hHalf

end Poincare4D.H1.Handle.I3C
