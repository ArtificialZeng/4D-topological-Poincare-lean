import BoundaryRefinementCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualMarkedBoundaryRefinement
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalSameCapBoundaryFrame
open ActualOriginalBoundarySelfCleaning ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X]

/-- The actual compact obstacles supply the child of the SAME stored chart marking. -/
theorem markedBoundaryRefinement_exists (cap g : ℂ → X) (C : Set ℂ)
    (hcap : ContinuousOn cap disk) (hg : ContinuousOn g C) (hC : IsCompact C)
    (hclean : BoundarySelfClean cap)
    (hcircle : Disjoint (cap '' sphere (0:ℂ) 1) (g '' C))
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a) :
    Nonempty (MarkedBoundaryRefinement cap g C c β a S) := by
  obtain ⟨δ,r,hδ,hδOld,hr,hrOld,hRoom⟩ :=
    markedBoundaryActualAvoidanceRoom cap g C hcap hg hC hclean hcircle c β a S
  have hSub : markedBoundaryAnnulus δ ×ˢ ball (0:ℂ) r ⊆
      markedBoundaryAnnulus S.delta ×ˢ ball (0:ℂ) S.radius := by
    intro p hp
    exact (hRoom hp).1
  have hδa : δ<a := hδOld.trans ((half_lt_self S.delta_pos).trans S.delta_lt)
  let child := restrictMarkedBoundarySolidTorus cap c β a S δ r hδ hδa hr hSub
  refine ⟨{
    child := child
    delta_lt := hδOld
    radius_lt := hrOld
    whole_product_clear := fun p hp => (hRoom hp).2
    whole_cap_recognition := ?_
    closed_clear := ?_
  }⟩
  · intro p hp x hx
    constructor
    · intro heq
      exact cap_eq_forces_zero_of_avoids cap g C c β a S p (hSub hp)
        (hRoom hp).2 x hx heq
    · rintro ⟨hw,hxcoord⟩
      have hpEq : p=(x,0) := Prod.ext hxcoord hw
      have hz : x∈markedBoundaryAnnulus child.delta := hxcoord ▸ hp.1
      rw [hpEq]
      exact child.zero x hz
  · apply Set.disjoint_left.mpr
    rintro y ⟨p,rfl⟩ hy
    exact (hRoom (closed_parameters_mem_room hδ hr p)).2 hy

theorem markedBoundaryRefinementTarget_holds : markedBoundaryRefinementTarget := by
  intro X _ _ _ _ cap g C hcap hg hC hclean hcircle c β a S
  exact markedBoundaryRefinement_exists cap g C hcap hg hC hclean hcircle c β a S

end Poincare4D.ActualMarkedBoundaryRefinement
#print axioms Poincare4D.ActualMarkedBoundaryRefinement.markedBoundaryRefinementTarget_holds
