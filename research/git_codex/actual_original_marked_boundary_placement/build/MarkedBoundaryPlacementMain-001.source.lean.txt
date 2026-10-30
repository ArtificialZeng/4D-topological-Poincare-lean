import MarkedOpenCarrierRoomCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalMarkedBoundaryPlacement
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalSameCapBoundaryFrame
open ActualMarkedComparisonPhysicalRoom ActualOriginalMarkedBoundaryIsolation
open ActualMarkedBoundaryRefinement

/-- Actual caller-open placement by restriction of the SAME already isolated mark. -/
theorem markedBoundaryPlacementTarget_holds : markedBoundaryPlacementTarget := by
  intro X _ _ _ _ cap g C c β a S R O hO hcircle
  obtain ⟨δ,r,hδ,hδOld,hr,hrOld,hInside⟩ := markedOpenCarrierRoom cap c β a R.child O hO hcircle
  have hSub : markedBoundaryAnnulus δ ×ˢ ball (0:ℂ) r ⊆
      markedBoundaryAnnulus R.child.delta ×ˢ ball (0:ℂ) R.child.radius := fun p hp => (hInside hp).1
  have hδa : δ<a := by linarith [R.child.delta_pos,R.child.delta_lt]
  let N := restrictMarkedBoundarySolidTorus cap c β a R.child δ r hδ hδa hr hSub
  let placed : MarkedBoundaryRefinement cap g C c β a S := {
    child := N
    delta_lt := by change δ<S.delta/2; linarith [R.delta_lt,R.child.delta_pos]
    radius_lt := by change r<S.radius; exact hrOld.trans R.radius_lt
    whole_product_clear := by
      intro p hp
      exact R.whole_product_clear p (@hSub p hp)
    whole_cap_recognition := by
      intro p hp x hx
      exact R.whole_cap_recognition p (@hSub p hp) x hx
    closed_clear := by
      apply Set.disjoint_left.mpr
      rintro q ⟨p,rfl⟩ hq
      have hp := closed_parameters_mem_room hδ hr p
      exact R.whole_product_clear ((p.1:ℂ),(p.2:ℂ)) (@hSub ((p.1:ℂ),(p.2:ℂ)) hp) hq
  }
  exact ⟨{
    placed := placed
    delta_lt := hδOld
    radius_lt := hrOld
    product_in_open := fun p hp => (hInside hp).2
    closed_in_open := by
      rintro q ⟨p,rfl⟩
      exact (@hInside ((p.1:ℂ),(p.2:ℂ)) (closed_parameters_mem_room hδ hr p)).2
  }⟩

end Poincare4D.ActualOriginalMarkedBoundaryPlacement
#print axioms Poincare4D.ActualOriginalMarkedBoundaryPlacement.markedBoundaryPlacementTarget_holds
