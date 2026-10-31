import SelfPushOffCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSelfPlumbingPushOff
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualDoublePointPlumbing
open ActualOriginalIsolatedMixedPlumbing ActualOriginalClosedMixedPairs
open ActualOriginalInteriorSelfPlumbing ActualOriginalFiniteSelfPlumbing

theorem selfPushOffCellTarget_holds : selfPushOffCellTarget := by
  intro X _ _ _ _ f S x y q P delta hd hne
  have hc := ball_subset_closedBall hd
  refine ⟨{
    left_in := push_left_in P hc
    right_in := push_right_in P hc
    left_collision := push_left_collision P hc hne
    right_collision := push_right_collision P hc hne
    left_source := push_left_source P hc
    right_source := push_right_source P hc
    left_actual := push_left_actual P hc
    right_actual := push_right_actual P hc
    physical_distinct := push_physical_distinct P hc hne
    left_source_pairs := push_left_hits P hc hne
    right_source_pairs := push_right_hits P hc hne
    left_count := ?_
    right_count := ?_
  }⟩
  · rw [push_left_hits P hc hne]
    exact ncard_singleton _
  · rw [push_right_hits P hc hne]
    exact ncard_singleton _

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Direct consumer of every SAME existing physical-image-indexed family.
No alternative original cap, new chart or radius is selected. Empty families
are included by the literal universal quantifier. -/
theorem existing_finite_family_push_off
    (f g : ℂ → X) (S K : Set ℂ)
    (Q : ActualOriginalFiniteMixedPlumbing.FiniteMixedPlumbingFamily f g S K)
    (F : FiniteSelfPlumbingFamily f g S K Q)
    (q : SelfCenters f S) (delta : ℂ)
    (hd : delta∈ball (0:ℂ) (F.localData q).localData.plumbing.radius) (hne : delta≠0) :
    Nonempty (SelfPushOffCellData (F.localData q) delta) :=
  selfPushOffCellTarget_holds X f S (F.leftPoint q) (F.rightPoint q) q.val (F.localData q) delta hd hne

end Poincare4D.ActualSelfPlumbingPushOff
#print axioms Poincare4D.ActualSelfPlumbingPushOff.selfPushOffCellTarget_holds
#print axioms Poincare4D.ActualSelfPlumbingPushOff.existing_finite_family_push_off
