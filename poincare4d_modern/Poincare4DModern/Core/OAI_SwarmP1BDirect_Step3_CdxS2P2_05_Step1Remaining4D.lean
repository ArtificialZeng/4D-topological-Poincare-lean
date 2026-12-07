import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_CloseStep24D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_07_CloseHP1B_4D

set_option autoImplicit false
namespace Poincare4DModern.Core

/-- With the unconditional Step 2, the only remaining inputs to Pillar B
are the two V2 pieces of Step 1. -/
theorem cdxS2P2_hP1B_v3_of_step1_two_pieces
    (hP1 : P1BStep3Step1Piece1V2_MinusR6AndDuals)
    (hP2 : P1BStep3Step1Piece2V2_PlusCapsToHeight4AvoidSclean) :
    hP1B_v3 :=
  p1bStep3_sub1D_hP1B_v3_of_step1_and_step2
    (step3_prop181_step1_of_two_pieces hP1 hP2) cdxS2P2_prop181_step2_uncond

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS2P2_hP1B_v3_of_step1_two_pieces
