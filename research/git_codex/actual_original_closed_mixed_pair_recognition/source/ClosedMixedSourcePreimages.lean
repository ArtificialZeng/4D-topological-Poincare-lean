import ClosedMixedCellHomeomorph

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

/-- Exact whole-source preimage: a different part of the original sheet
cannot enter the physical cell outside this literal closed source footprint. -/
theorem closedMixed_left_source_preimage (P : IsolatedMixedPlumbing f g S K x y q) :
    S∩f ⁻¹' mixedCell P=closedBall x P.plumbing.radius := by
  ext z
  constructor
  · rintro ⟨hzS,hzCell⟩
    have hcoord := (mixedCell_chart_mapsTo P hzCell).1
    rw [P.left_entire_axis z hzS (mixedCell_subset_neighborhood P hzCell)] at hcoord
    simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hcoord
  · intro hz
    have hu : z-x∈closedBall (0:ℂ) P.plumbing.radius := by
      simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hz
    have heq : x+(z-x)=z := by abel
    refine ⟨?_,?_⟩
    · simpa only [heq] using P.left_actual_source (z-x) hu
    · have h0 : (0:ℂ)∈closedBall (0:ℂ) P.plumbing.radius :=
        mem_closedBall_self P.plumbing.radius_pos.le
      have hmem := mixedCell_inverse_mapsTo P
        (show (z-x,0)∈closedPolydisk P.plumbing.radius from ⟨hu,h0⟩)
      rwa [P.plumbing.left_eq (z-x) hu,heq] at hmem

theorem closedMixed_right_source_preimage (P : IsolatedMixedPlumbing f g S K x y q) :
    K∩g ⁻¹' mixedCell P=closedBall y P.plumbing.radius := by
  ext z
  constructor
  · rintro ⟨hzK,hzCell⟩
    have hcoord := (mixedCell_chart_mapsTo P hzCell).2
    rw [P.right_entire_axis z hzK (mixedCell_subset_neighborhood P hzCell)] at hcoord
    simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hcoord
  · intro hz
    have hu : z-y∈closedBall (0:ℂ) P.plumbing.radius := by
      simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hz
    have heq : y+(z-y)=z := by abel
    refine ⟨?_,?_⟩
    · simpa only [heq] using P.right_actual_source (z-y) hu
    · have h0 : (0:ℂ)∈closedBall (0:ℂ) P.plumbing.radius :=
        mem_closedBall_self P.plumbing.radius_pos.le
      have hmem : H1 P.plumbing.normalForm (z-y,0)∈mixedCell P :=
        Or.inr ⟨(z-y,0),⟨hu,h0⟩,rfl⟩
      rwa [P.plumbing.right_eq (z-y) hu,heq] at hmem

end Poincare4D.ActualOriginalClosedMixedPairs
#print axioms Poincare4D.ActualOriginalClosedMixedPairs.closedMixed_left_source_preimage
#print axioms Poincare4D.ActualOriginalClosedMixedPairs.closedMixed_right_source_preimage
