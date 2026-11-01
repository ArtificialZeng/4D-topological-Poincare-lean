import CurvedCompactTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCurvedPhaseCompactControl
open Set Function Filter Metric Topology
open ActualCurvedTorusPhaseReduction ClosedBoundaryTwistPatch

theorem curvedPhaseJointContinuityTarget_holds : curvedPhaseJointContinuityTarget := by
  intro beta
  have hk : Continuous cutoff := cutoff_smooth.continuous
  unfold phaseReduced phaseA phaseB
  fun_prop
end Poincare4D.ActualCurvedPhaseCompactControl
#print axioms Poincare4D.ActualCurvedPhaseCompactControl.curvedPhaseJointContinuityTarget_holds
