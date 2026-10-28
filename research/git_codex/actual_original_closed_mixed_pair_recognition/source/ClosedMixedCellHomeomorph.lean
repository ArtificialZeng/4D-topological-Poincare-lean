import ClosedMixedPairTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalClosedMixedPairs
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualOriginalIsolatedMixedPlumbing ActualDoublePointPlumbing
open ActualOriginalFiniteMixedPlumbing

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  {f g : ℂ → X} {S K : Set ℂ} {x y : ℂ} {q : X}

/-- Coordinate swap preserves the full closed polydisk, so the two plumbing
parametrizations have exactly the same physical closed support. -/
theorem mixedCell_eq_inverse_image (P : IsolatedMixedPlumbing f g S K x y q) :
    mixedCell P=H0 P.plumbing.normalForm '' closedPolydisk P.plumbing.radius := by
  apply Subset.antisymm
  · rintro z (⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)
    · exact ⟨u,hu,rfl⟩
    · exact ⟨u.swap,swap_mem_closedPolydisk hu,rfl⟩
  · exact subset_union_left

theorem mixedCell_chart_source (P : IsolatedMixedPlumbing f g S K x y q) :
    mixedCell P⊆P.plumbing.normalForm.chart.source :=
  (mixedCell_subset_neighborhood P).trans P.neighborhood_chart

theorem mixedCell_chart_mapsTo (P : IsolatedMixedPlumbing f g S K x y q) :
    MapsTo P.plumbing.normalForm.chart (mixedCell P) (closedPolydisk P.plumbing.radius) := by
  intro z hz
  rw [mixedCell_eq_inverse_image P] at hz
  rcases hz with ⟨u,hu,rfl⟩
  change P.plumbing.normalForm.chart (P.plumbing.normalForm.chart.symm u)∈_
  have heq : P.plumbing.normalForm.chart (P.plumbing.normalForm.chart.symm u)=u :=
    P.plumbing.normalForm.chart.toOpenPartialHomeomorph.right_inv (P.plumbing.closed_target hu)
  rwa [heq]

theorem mixedCell_inverse_mapsTo (P : IsolatedMixedPlumbing f g S K x y q) :
    MapsTo (H0 P.plumbing.normalForm) (closedPolydisk P.plumbing.radius) (mixedCell P) := by
  intro u hu
  exact Or.inl ⟨u,hu,rfl⟩

/-- The actual original chart, restricted to the WHOLE physical closed cell.
No radius, cell or chart is reselected. -/
def closedMixedCellHomeomorph (P : IsolatedMixedPlumbing f g S K x y q) :
    {z : X // z∈mixedCell P} ≃ₜ {z : Ambient // z∈closedPolydisk P.plumbing.radius} where
  toFun z := ⟨P.plumbing.normalForm.chart z.val,mixedCell_chart_mapsTo P z.property⟩
  invFun u := ⟨H0 P.plumbing.normalForm u.val,mixedCell_inverse_mapsTo P u.property⟩
  left_inv z := Subtype.ext (P.plumbing.normalForm.chart.toOpenPartialHomeomorph.left_inv
    (mixedCell_chart_source P z.property))
  right_inv u := Subtype.ext (P.plumbing.normalForm.chart.toOpenPartialHomeomorph.right_inv
    (P.plumbing.closed_target u.property))
  continuous_toFun := (P.plumbing.normalForm.chart.contMDiffOn.continuousOn.mono
    (mixedCell_chart_source P)).domRestrict.subtype_mk _
  continuous_invFun := (P.plumbing.normalForm.chart.symm.contMDiffOn.continuousOn.mono
    P.plumbing.closed_target).domRestrict.subtype_mk _

theorem closedMixedCellHomeomorph_apply (P : IsolatedMixedPlumbing f g S K x y q)
    (z : {z : X // z∈mixedCell P}) :
    (closedMixedCellHomeomorph P z).val=P.plumbing.normalForm.chart z.val := rfl

end Poincare4D.ActualOriginalClosedMixedPairs
#print axioms Poincare4D.ActualOriginalClosedMixedPairs.closedMixedCellHomeomorph
