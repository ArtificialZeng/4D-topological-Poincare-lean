import I3CContourLocalCharts
import I3CAnchoredBoundaryExtension
import I3CExchangeCloseBoundary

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

theorem anchoredContourFinitenessLeaf_holds (R : OriginalRealization U) :
    AnchoredContourFinitenessLeaf R :=
  anchored_contour_finiteness_of_local_charts R (anchoredContourLocalChartsLeaf_holds R)

/-- The actual DGP input for the singleton branch is inhabited and its
contour space has the newly supplied local charts. -/
theorem original_single_mark_disks_have_finite_contours {R : OriginalRealization U} {m b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} {A : Presentation X} (h : OriginalDisks R m b A)
    (hCount : A.count ≤ 1) :
    ∃ D : AnchoredEmbeddedBatch R m b N A, Finite D.exchangeGeometry.Components := by
  obtain ⟨F,hF⟩ := disjoint_anchored_collars_of_at_most_one_mark (N := N) h hCount
  obtain ⟨D⟩ := embedded_batch_of_disjoint_anchored_collars R m b DGP.diskGeneralPosition_holds F hF
  exact ⟨D,anchoredContourFinitenessLeaf_holds R m b X N A D⟩

theorem i3GeometryW_of_boundary_extension_and_cut_updates (R : OriginalRealization U)
    (hExt : AnchoredBoundaryExtensionLeaf R) (hSelect : BoundaryEncounterSelectionLeaf R)
    (hInterior : InteriorCutUpdateLeaf R) (hHalf : HalfCutUpdateLeaf R) :
    i3GeometryW R :=
  i3GeometryW_of_boundary_selection_and_cut_updates R
    (disjoint_anchored_boundaries_of_extension R hExt) (anchoredContourLocalChartsLeaf_holds R)
    hSelect hInterior hHalf

#print axioms anchoredContourLocalChartsLeaf_holds
#print axioms original_single_mark_disks_have_finite_contours
#print axioms i3GeometryW_of_boundary_extension_and_cut_updates

end Poincare4D.H1.Handle.I3C
