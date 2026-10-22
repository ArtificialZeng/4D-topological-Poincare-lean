import LensSourceComparison

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped unitInterval Manifold ContDiff
namespace Poincare4D.WholeWhitneyCollar
open CleanSphereArcs WhiskeredWhitney ActualWhitneyCircle SmoothDisjointSphereArcs
universe u

theorem circleMap_lower {X : Type u} [TopologicalSpace X] (A : CleanArcPair X)
    (z : Circle) (hz : z.val.im≤0) : circleMap A z=A.right (circleTime z) := by
  change (if 0≤z.val.im then A.left (circleTime z) else A.right (circleTime z))=_
  split_ifs with hh
  · have he : z.val.im=0 := le_antisymm hz hh
    rcases circleTime_eq_of_im_zero z he with ht|ht
    · rw [ht]; exact A.start
    · rw [ht]; exact A.finish
  · rfl

/-- The ORIGINAL continuous null-disk is source-transferred, with both WHOLE
edge equations. This theorem asserts continuity only, never round-source
smoothness or a yet-unproved collar germ. -/
theorem source_transferred_filling {X : Type u} [TopologicalSpace X]
    (A : CleanArcPair X) (D : C(ClosedDisk,X))
    (hD : ∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩=circleMap A z) :
    ∃ (E : Lens ≃ₜ ClosedDisk), BoundaryComparison E ∧
      ∃ F : C(Lens,X), (∀ z, F z=D (E z)) ∧
        (∀ t : unitInterval, F (lensDiam t)=A.left t) ∧
        (∀ t : unitInterval, F (lensUpper t)=A.right t) := by
  obtain ⟨E,hE⟩ := sourceComparisonTarget_holds
  let F : C(Lens,X) := D.comp ⟨E,E.continuous⟩
  refine ⟨E,hE,F,fun _=>rfl,?_,?_⟩
  · intro t
    obtain ⟨z,hz,ht,hs⟩ := hE.1 t
    change D (E (lensDiam t))=A.left t
    rw [hz,hD]
    change (if 0≤z.val.im then A.left (circleTime z) else A.right (circleTime z))=_
    rw [ite_eq_left hs,ht]
  · intro t
    obtain ⟨z,hz,ht,hs⟩ := hE.2 t
    change D (E (lensUpper t))=A.right t
    rw [hz,hD,circleMap_lower A z hs,ht]

/-- Exact SAME C4 smooth extensions and C3 continuous filling; the source
comparison fixes all boundary parameters, including both actual corners. -/
theorem smooth_pair_source_transferred_filling
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
    {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
    (A : SmoothCleanArcPair J X) (D : C(ClosedDisk,X))
    (hD : ∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩=circleMap A.pair z) :
    ∃ (E : Lens ≃ₜ ClosedDisk), BoundaryComparison E ∧
      ∃ F : C(Lens,X), (∀ z, F z=D (E z)) ∧
        (∀ t : unitInterval, F (lensDiam t)=A.leftExtension t) ∧
        (∀ t : unitInterval, F (lensUpper t)=A.rightExtension t) := by
  obtain ⟨E,hE,F,hF,hL,hR⟩ := source_transferred_filling A.pair D hD
  exact ⟨E,hE,F,hF,fun t=>(hL t).trans (A.left_agrees t),fun t=>(hR t).trans (A.right_agrees t)⟩

end Poincare4D.WholeWhitneyCollar
