import I3CContourCompact
import I3CCollarSeparation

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

theorem disjoint_anchored_boundaries_of_at_most_one_mark {R : OriginalRealization U} {m b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} {A : Presentation X} (h : OriginalDisks R m b A)
    (hCount : A.count ≤ 1) : ∃ F : AnchoredCollarBatch R m b N A, F.disjointBoundaries := by
  obtain ⟨F⟩ := original_disks_produce_anchored_collars (N := N) A h
  refine ⟨F,?_⟩
  intro i j hij
  exact (hij (Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega))).elim

theorem i3GeometryW_of_disjoint_boundaries_local_charts_and_cut_updates
    (R : OriginalRealization U) (hBound : DisjointAnchoredBoundariesLeaf R)
    (hLocal : AnchoredContourLocalChartsLeaf R) (hSelect : InnermostExchangeSelectionLeaf R)
    (hCircle : InteriorCutUpdateLeaf R) (hHalf : HalfCutUpdateLeaf R) : i3GeometryW R :=
  i3GeometryW_of_collars_and_cut_updates R (disjoint_anchored_collars_of_disjoint_boundaries hBound)
    (anchored_contour_finiteness_of_local_charts R hLocal) hSelect hCircle hHalf

end Poincare4D.H1.Handle.I3C
