import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_NeckUpperV2_5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_A5_Step2V2OfSingleSlide5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The concrete geometry discharges the single-slide interface and realizes
the complete controlled block product on the prepared marked cobordism. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer

theorem step2_singleAnnularHandleSlideUpperHalf5D :
    Step2SingleAnnularHandleSlideUpperHalf5D_A5 :=
  @exists_single_annular_handle_slide_upperHalf_v2_5d

theorem step2_realizeControlledPreparedProduct5D :
    Step2RealizeControlledPreparedProduct5D :=
  step2RealizeControlledPreparedProduct5D_of_singleSlide_A5
    step2_singleAnnularHandleSlideUpperHalf5D

theorem step2_obligation_v2 :
    BKKPR20Step2Obligation5D_v2 :=
  step2_v2_of_preparedProduct5D step2_realizeControlledPreparedProduct5D

#print axioms step2_singleAnnularHandleSlideUpperHalf5D
#print axioms step2_realizeControlledPreparedProduct5D
#print axioms step2_obligation_v2

end Poincare4DModern.Outer
