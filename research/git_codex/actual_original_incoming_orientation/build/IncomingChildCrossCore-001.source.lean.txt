import IncomingChildCrossTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Metric
open ThreeStageSmoothAtlas

theorem incomingChildCrossSignsTarget_holds : incomingChildCrossSignsTarget := by
  intro T v D b p q h
  have hp := Incoming.childcp3_cross D p q h
  have hf := Incoming.cross_facts D q.property
  have hδ := Incoming.seamDelta_pos T v
  have hOuter := ThreeStageSmoothAtlas.outerRadius_gt (T.kinkCount 1 v)
  have hR : q.val.1.im < FiniteKinkPorts.outerRadius (T.kinkCount 1 v) := by
    linarith [(abs_lt.mp hf.2.2.1).2]
  constructor
  · rw [hp.2]
    exact childInverseWindowOrientationTarget_holds _ _ _ _ hδ q.val (Incoming.win_cross_child hf.1) hR
  · exact child_coordinate_det_positive _ _ _ q.val hδ (sub_pos.mpr hR)

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.incomingChildCrossSignsTarget_holds
