import NativeMeetingTrueBlock
import NativeMeetingIntegerSign

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace Poincare4D.ActualWhitneyMeetingEndpointSignComparison
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open NormalTubeParallelTransversality ActualWholeWhitneyBoundarySection

theorem nativeMeetingEndpointSignTarget_holds : nativeMeetingEndpointSignTarget := by
  intro X _ _ _ _ r s O T Q S a b A γL γR E t htime v h _htrans
  have hk : (normalBallMatrix b).det≠0 := source_equiv_matrix_det_ne_zero (normalBallValueDerivative b)
  have hc : (tubeAmbientMatrix Q S b v).det≠0 := ambient_equiv_matrix_det_ne_zero (tubeAmbientEquiv Q S b v)
  have hp := sourceArcMatrix_det_ne_zero E t htime
  have hd := actual_meeting_determinant_identity E t v h
  refine ⟨hk,hc,hp,hd,?_⟩
  change integerSign (actualJointMatrix E t v h).det=_
  exact integerSign_solve_corrections _ _ _ _ _ hk hc hp hd

end Poincare4D.ActualWhitneyMeetingEndpointSignComparison
#print axioms Poincare4D.ActualWhitneyMeetingEndpointSignComparison.nativeMeetingEndpointSignTarget_holds
