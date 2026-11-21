import I3CLinkedReduction6
import I3CBoundaryEncounter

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

theorem linkedBoundaryEncounterSelectionLeaf_holds (R : OriginalRealization U) :
    I3U.LinkedBoundaryEncounterSelectionLeaf R :=
  I3U.linked_boundary_encounter_of_unlinked R (boundaryEncounterSelectionLeaf_holds R)

theorem i3GeometryW_of_linked_half_cut_update (R : OriginalRealization U) :
    I3U.LinkedHalfCutUpdateLeaf R → i3GeometryW R :=
  i3GeometryW_of_linked_selection_and_half_update R (linkedBoundaryEncounterSelectionLeaf_holds R)

end Poincare4D.H1.Handle.I3C
