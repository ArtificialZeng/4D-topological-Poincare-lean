import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_45_RichPiece2KernelAudit4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P1Graft_CloseReadyGraftEnv4D

/-!
Literal rich Step 1 assembly, using the actual guarded graft environment,
the equator slide, the clean Stage-2 sphere construction, and the
buffer-protected positive height-four grope construction.
-/

set_option autoImplicit false
set_option linter.unusedVariables true

namespace Poincare4DModern.Core

theorem cdxS2P2_step1_piece1Rich_uncond : P1BStep3P181S3_S1_Piece1Rich :=
  cdxS1_piece1Rich_of_readyEnv_only p1Graft_graftEnvOfReady_uncond

theorem cdxS2P2_prop181_step1_uncond : P1BStep3Prop181_Step1_Half1Height2AndR6Minus :=
  p1bStep3_p181s3_step1_of_rich_pieces
    cdxS2P2_step1_piece1Rich_uncond cdxS1_clearSrawRich_uncond
    cdxS2P2_step1_piece2Rich_uncond

theorem cdxS2P2_hP1B_3A_uncond :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) :=
  p1bStep3_p181s3_hP1B_3A_of_step1_only cdxS2P2_prop181_step1_uncond

theorem cdxS2P2_hP1B_v3_uncond : Poincare4DModern.Core.hP1B_v3 :=
  p1bStep3_p181s3_hP1B_v3_of_rich_pieces
    cdxS2P2_step1_piece1Rich_uncond cdxS1_clearSrawRich_uncond
    cdxS2P2_step1_piece2Rich_uncond

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1Graft_graftEnvOfReady_uncond
#print axioms Poincare4DModern.Core.cdxS2P2_step1_piece1Rich_uncond
#print axioms Poincare4DModern.Core.cdxS1_clearSrawRich_uncond
#print axioms Poincare4DModern.Core.cdxS2P2_step1_piece2Rich_uncond
#print axioms Poincare4DModern.Core.cdxS2P2_prop181_step1_uncond
#print axioms Poincare4DModern.Core.cdxS2P2_hP1B_3A_uncond
#print axioms Poincare4DModern.Core.cdxS2P2_hP1B_v3_uncond
