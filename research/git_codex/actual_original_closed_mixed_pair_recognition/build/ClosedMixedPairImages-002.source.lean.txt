import ClosedMixedSourcePreimages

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

/-- The full original left sheet inside the closed physical cell, under the
actual native chart, is EXACTLY the full first coordinate core disk. -/
theorem closedMixed_left_model_image (P : IsolatedMixedPlumbing f g S K x y q) :
    P.plumbing.normalForm.chart '' (f '' S∩mixedCell P)=leftCore P.plumbing.radius := by
  ext u
  constructor
  · rintro ⟨z,⟨⟨t,ht,rfl⟩,hCell⟩,rfl⟩
    refine ⟨mixedCell_chart_mapsTo P hCell,?_⟩
    rw [P.left_entire_axis t ht (mixedCell_subset_neighborhood P hCell)]
  · rintro ⟨hu,haxis⟩
    have ht : x+u.1∈S := P.left_actual_source u.1 hu.1
    have h0 : (0:ℂ)∈closedBall (0:ℂ) P.plumbing.radius :=
      mem_closedBall_self P.plumbing.radius_pos.le
    have hCell : f (x+u.1)∈mixedCell P := by
      have hm := mixedCell_inverse_mapsTo P
        (show (u.1,0)∈closedPolydisk P.plumbing.radius from ⟨hu.1,h0⟩)
      rwa [P.plumbing.left_eq u.1 hu.1] at hm
    refine ⟨f (x+u.1),⟨⟨x+u.1,ht,rfl⟩,hCell⟩,?_⟩
    have heq : (x+u.1)-x=u.1 := by abel
    rw [P.left_entire_axis (x+u.1) ht (mixedCell_subset_neighborhood P hCell),heq]
    exact Prod.ext rfl haxis.symm

theorem closedMixed_right_model_image (P : IsolatedMixedPlumbing f g S K x y q) :
    P.plumbing.normalForm.chart '' (g '' K∩mixedCell P)=rightCore P.plumbing.radius := by
  ext u
  constructor
  · rintro ⟨z,⟨⟨t,ht,rfl⟩,hCell⟩,rfl⟩
    refine ⟨mixedCell_chart_mapsTo P hCell,?_⟩
    rw [P.right_entire_axis t ht (mixedCell_subset_neighborhood P hCell)]
  · rintro ⟨hu,haxis⟩
    have ht : y+u.2∈K := P.right_actual_source u.2 hu.2
    have h0 : (0:ℂ)∈closedBall (0:ℂ) P.plumbing.radius :=
      mem_closedBall_self P.plumbing.radius_pos.le
    have hCell : g (y+u.2)∈mixedCell P := by
      have hm : H1 P.plumbing.normalForm (u.2,0)∈mixedCell P :=
        Or.inr ⟨(u.2,0),⟨hu.2,h0⟩,rfl⟩
      rwa [P.plumbing.right_eq u.2 hu.2] at hm
    refine ⟨g (y+u.2),⟨⟨y+u.2,ht,rfl⟩,hCell⟩,?_⟩
    have heq : (y+u.2)-y=u.2 := by abel
    rw [P.right_entire_axis (y+u.2) ht (mixedCell_subset_neighborhood P hCell),heq]
    exact Prod.ext haxis.symm rfl

/-- The two WHOLE original sheets have exactly the original physical
intersection q inside this full closed cell. -/
theorem closedMixed_common_image (P : IsolatedMixedPlumbing f g S K x y q) :
    (f '' S∩g '' K)∩mixedCell P={q} := by
  ext z
  constructor
  · rintro ⟨⟨⟨t,ht,hft⟩,⟨v,hv,hgv⟩⟩,hCell⟩
    have hleft : P.plumbing.normalForm.chart z=(t-x,0) := by
      rw [←hft]
      exact P.left_entire_axis t ht (mixedCell_subset_neighborhood P (hft.symm ▸ hCell))
    have hright : P.plumbing.normalForm.chart z=(0,v-y) := by
      rw [←hgv]
      exact P.right_entire_axis v hv (mixedCell_subset_neighborhood P (hgv.symm ▸ hCell))
    have hzero : P.plumbing.normalForm.chart z=0 := by
      apply Prod.ext
      · rw [hright]
        rfl
      · rw [hleft]
        rfl
    apply mem_singleton_iff.mpr
    calc z=P.plumbing.normalForm.chart.symm (P.plumbing.normalForm.chart z) :=
      (P.plumbing.normalForm.chart.toOpenPartialHomeomorph.left_inv
        (mixedCell_chart_source P hCell)).symm
      _=P.plumbing.normalForm.chart.symm 0 := congrArg _ hzero
      _=q := P.plumbing.left_center
  · intro hz
    have heq : z=q := mem_singleton_iff.mp hz
    subst z
    have h0 : (0:ℂ)∈closedBall (0:ℂ) P.plumbing.radius :=
      mem_closedBall_self P.plumbing.radius_pos.le
    have hx : x∈S := by simpa only [add_zero] using P.left_actual_source 0 h0
    have hy : y∈K := by simpa only [add_zero] using P.right_actual_source 0 h0
    have hfx : f x=q := by
      simpa only [add_zero] using (P.plumbing.left_eq 0 h0).symm.trans P.plumbing.left_center
    have hgy : g y=q := by
      simpa only [add_zero] using (P.plumbing.right_eq 0 h0).symm.trans P.plumbing.right_center
    refine ⟨⟨⟨x,hx,hfx⟩,⟨y,hy,hgy⟩⟩,?_⟩
    have hmem := mixedCell_inverse_mapsTo P
      (show (0:Ambient)∈closedPolydisk P.plumbing.radius from ⟨h0,h0⟩)
    change H0 P.plumbing.normalForm (0,0)∈mixedCell P at hmem
    rwa [P.plumbing.left_center] at hmem

end Poincare4D.ActualOriginalClosedMixedPairs
#print axioms Poincare4D.ActualOriginalClosedMixedPairs.closedMixed_common_image
