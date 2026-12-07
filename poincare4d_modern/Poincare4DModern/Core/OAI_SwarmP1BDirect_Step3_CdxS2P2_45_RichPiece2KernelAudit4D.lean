import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_CloseStep24D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_44_ReadyEnvPillarB4D

set_option autoImplicit false
set_option linter.unusedVariables true

-- Recheck the literal frozen target types and the kernel dependencies.
#print axioms Poincare4DModern.Core.cdxS2P2_step2_P2_uncond
#print axioms Poincare4DModern.Core.cdxS2P2_prop181_step2_uncond
#print axioms Poincare4DModern.Core.cdxS2P2_step1_piece2Rich_uncond
#print axioms Poincare4DModern.Core.cdxS1_clearSrawRich_uncond
#print axioms Poincare4DModern.Core.cdxS2P2_step1_of_piece1Rich
#print axioms Poincare4DModern.Core.cdxS2P2_hP1B_v3_of_piece1Rich
#print axioms Poincare4DModern.Core.cdxS2P2_step1_of_readyEnv_only
#print axioms Poincare4DModern.Core.cdxS2P2_hP1B_v3_of_readyEnv_only

namespace Poincare4DModern.Core

example : P1BStep3Step2_P2_SpliceClearFinalizeOnTwisted :=
  cdxS2P2_step2_P2_uncond

example : P1BStep3Prop181_Step2_MinusFillsG7 :=
  cdxS2P2_prop181_step2_uncond

example : P1BStep3P181S3_S1_Piece2Rich :=
  cdxS2P2_step1_piece2Rich_uncond

end Poincare4DModern.Core
