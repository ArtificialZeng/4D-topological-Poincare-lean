import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_43_CloseRichPiece2_4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_32_CloseEquatorSlide4D

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core

/-- Equator sliding and the rich Piece 2 and 3 constructions are closed.
The remaining literal Step 1 input is actual post-graft live environments. -/
theorem cdxS2P2_step1_of_readyEnv_only
    (hEnv : CdxUltra3AGraftEnvOfReady) : P1BStep3Prop181_Step1_Half1Height2AndR6Minus :=
  cdxS2P2_step1_of_piece1Rich (cdxS1_piece1Rich_of_readyEnv_only hEnv)

theorem cdxS2P2_hP1B_v3_of_readyEnv_only
    (hEnv : CdxUltra3AGraftEnvOfReady) : hP1B_v3 :=
  cdxS2P2_hP1B_v3_of_piece1Rich (cdxS1_piece1Rich_of_readyEnv_only hEnv)

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS2P2_step1_of_readyEnv_only
#print axioms Poincare4DModern.Core.cdxS2P2_hP1B_v3_of_readyEnv_only
