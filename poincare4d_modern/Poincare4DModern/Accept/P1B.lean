import Poincare4DModern.Core.OAISeparatedGeometricTowerAssemblyV3_4D

theorem Poincare4DModern.Accept.p1b_closed
    (hSep : Poincare4DModern.Core.P1BHeight2CoreCapSeparationV3)
    (hAssembly : Poincare4DModern.Core.P1BSeparatedGeometricTowerAssemblyV3) :
    Poincare4DModern.Core.hP1B_v3 :=
  Poincare4DModern.Core.hP1B_v3_of_separatedGeometricTowerAssembly hSep hAssembly

#print axioms Poincare4DModern.Accept.p1b_closed
