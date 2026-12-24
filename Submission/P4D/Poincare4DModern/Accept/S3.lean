import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SelectedA7RawNecks5D

set_option maxSynthPendingDepth 3

noncomputable section


theorem Poincare4DModern.Accept.step3_closed
    (h : Poincare4DModern.Outer.Step3SelectedA7RawNeckProducerResidual5D) :
    Poincare4DModern.Outer.BKKPR20Step3Obligation5D_preparedSmoothNecks :=
  Poincare4DModern.Outer.step3_prepared_smooth_obligation_of_selectedA7Necks h

#print axioms Poincare4DModern.Accept.step3_closed
