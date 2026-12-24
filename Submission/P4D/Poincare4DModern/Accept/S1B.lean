import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2TradeLeveledStatement5D
import Submission.P4D.Poincare4DModern.Accept.A5e

set_option maxSynthPendingDepth 3

noncomputable section


theorem Poincare4DModern.Accept.step1B_closed
    (hTrade : Poincare4DModern.Outer.W2PreparedLeveledTrade5D) :
    Poincare4DModern.Outer.BKKPR20Step1BObligation5D_v2 :=
  Poincare4DModern.Outer.bkkpr20Step1BObligation5D_v2_of_leveledTrade
    hTrade Poincare4DModern.Accept.a5e_closed

#print axioms Poincare4DModern.Accept.step1B_closed
