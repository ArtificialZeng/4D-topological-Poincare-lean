import Poincare4DModern.Accept.P1A
import Poincare4DModern.Accept.P1B

theorem Poincare4DModern.Accept.det_closed
    (hCasson : Poincare4DModern.Core.P1ACassonSequentialPendingHyp)
    (hWhitney : Poincare4DModern.Core.P1AWhitneyCompletionHyp_piece)
    (hTorus : Poincare4DModern.Core.P1AStage4TorusAttachments_piece)
    (hSep : Poincare4DModern.Core.P1BHeight2CoreCapSeparationV3)
    (hAssembly : Poincare4DModern.Core.P1BSeparatedGeometricTowerAssemblyV3) :
    Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETStatement :=
  Poincare4DModern.Core.twoScaleGenuineSmoothCInfDETStatement_of_v3
    (Poincare4DModern.Accept.p1a_closed hCasson hWhitney hTorus)
    (Poincare4DModern.Accept.p1b_closed hSep hAssembly)

#print axioms Poincare4DModern.Accept.det_closed
