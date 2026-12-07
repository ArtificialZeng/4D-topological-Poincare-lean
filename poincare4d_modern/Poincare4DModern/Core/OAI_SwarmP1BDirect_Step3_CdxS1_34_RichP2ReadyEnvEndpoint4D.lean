import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_33_ArbitraryInputGraft4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_56_RichPiece2Endpoint4D

/-! Import the independently compiled full rich Piece 2 and wire the exact endpoint. -/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core

theorem cdxS1_piece2Rich_uncond : P1BStep3P181S3_S1_Piece2Rich :=
  cdxUltra3A_piece2Rich_uncond

theorem cdxS1_step1_of_piece1Rich_only (hP1 : P1BStep3P181S3_S1_Piece1Rich) :
    P1BStep3Prop181_Step1_Half1Height2AndR6Minus :=
  cdxS1_step1_of_two_rich_pieces hP1 cdxS1_piece2Rich_uncond

theorem cdxS1_step1_of_readyEnv_only (hEnv : CdxUltra3AGraftEnvOfReady) :
    P1BStep3Prop181_Step1_Half1Height2AndR6Minus :=
  cdxS1_step1_of_piece1Rich_only (cdxS1_piece1Rich_of_readyEnv_only hEnv)

theorem cdxS1_hP1B_v3_of_readyEnv_only (hEnv : CdxUltra3AGraftEnvOfReady) :
    Poincare4DModern.Core.hP1B_v3 :=
  cdxS1_hP1B_v3_of_two_rich_pieces (cdxS1_piece1Rich_of_readyEnv_only hEnv) cdxS1_piece2Rich_uncond

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS1_piece2Rich_uncond
#print axioms Poincare4DModern.Core.cdxS1_step1_of_piece1Rich_only
#print axioms Poincare4DModern.Core.cdxS1_step1_of_readyEnv_only
#print axioms Poincare4DModern.Core.cdxS1_hP1B_v3_of_readyEnv_only
