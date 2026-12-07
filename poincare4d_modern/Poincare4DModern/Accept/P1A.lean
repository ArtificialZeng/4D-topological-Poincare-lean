import Poincare4DModern.Core.BKKPR15_16Stage3SequentialPendingCancellation4D

theorem Poincare4DModern.Accept.p1a_closed
    (hCasson : Poincare4DModern.Core.P1ACassonSequentialPendingHyp)
    (hWhitney : Poincare4DModern.Core.P1AWhitneyCompletionHyp_piece)
    (hTorus : Poincare4DModern.Core.P1AStage4TorusAttachments_piece) :
    Poincare4DModern.Core.hP1A_v3 :=
  Poincare4DModern.Core.p1a_reduction_v3_sequential_pending hCasson hWhitney hTorus

#print axioms Poincare4DModern.Accept.p1a_closed
