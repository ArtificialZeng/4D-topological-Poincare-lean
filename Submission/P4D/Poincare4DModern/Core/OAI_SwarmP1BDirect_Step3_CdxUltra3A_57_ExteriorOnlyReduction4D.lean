import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_56_RichPiece2Endpoint4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_45_GuardedDirectEndgame4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_61_PostGraftExterior4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true

noncomputable section
noncomputable section

namespace Poincare4DModern.Core

/-- After actual rich Piece 2 and Piece 3, only the concrete ready-input
graft/environment construction remains for literal frozen Step 1. -/
theorem cdxUltra3A_step1_of_ready_graft_env (hEnv : CdxUltra3AGraftEnvOfReady) :
    P1BStep3Prop181_Step1_Half1Height2AndR6Minus :=
  cdxUltra3A_step1_of_ready_graft_env_and_piece2 hEnv cdxUltra3A_piece2Rich_uncond

theorem cdxUltra3A_hP1B_3A_of_ready_graft_env (hEnv : CdxUltra3AGraftEnvOfReady) :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) :=
  p1bStep3_p181s3_hP1B_3A_of_step1_only (cdxUltra3A_step1_of_ready_graft_env hEnv)

theorem cdxUltra3A_hP1B_v3_of_ready_graft_env (hEnv : CdxUltra3AGraftEnvOfReady) :
    Poincare4DModern.Core.hP1B_v3 :=
  p1bStep3_p181s3_hP1B_v3_of_step1_only (cdxUltra3A_step1_of_ready_graft_env hEnv)

/-- An independent route asks only for the exterior stage on actual
already-grafted towers, rather than a new simultaneous graft. -/
theorem cdxUltra3A_step1_of_postGraftExterior (hExt : CdxUltra3APostGraftExteriorReady) :
    P1BStep3Prop181_Step1_Half1Height2AndR6Minus :=
  cdxUltra3A_step1_of_postGraftExterior_and_piece2 hExt cdxUltra3A_piece2Rich_uncond

theorem cdxUltra3A_hP1B_v3_of_postGraftExterior (hExt : CdxUltra3APostGraftExteriorReady) :
    Poincare4DModern.Core.hP1B_v3 :=
  p1bStep3_p181s3_hP1B_v3_of_step1_only (cdxUltra3A_step1_of_postGraftExterior hExt)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_step1_of_ready_graft_env
#print axioms Poincare4DModern.Core.cdxUltra3A_hP1B_3A_of_ready_graft_env
#print axioms Poincare4DModern.Core.cdxUltra3A_hP1B_v3_of_ready_graft_env
#print axioms Poincare4DModern.Core.cdxUltra3A_step1_of_postGraftExterior
#print axioms Poincare4DModern.Core.cdxUltra3A_hP1B_v3_of_postGraftExterior
