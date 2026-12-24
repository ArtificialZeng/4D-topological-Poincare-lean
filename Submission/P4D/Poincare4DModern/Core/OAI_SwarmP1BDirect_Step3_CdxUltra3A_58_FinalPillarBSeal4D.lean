import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_57_ExteriorOnlyReduction4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_67_P1GraftReadyEnv4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true

noncomputable section
noncomputable section

namespace Poincare4DModern.Core

/-- The literal frozen Prop. 18.1 Step 1 output, from the actual
fresh guarded input, complete graft, exterior slots, cleaned spheres,
and exact-collar positive grope construction. -/
theorem cdxUltra3A_prop181_step1_uncond : P1BStep3Prop181_Step1_Half1Height2AndR6Minus :=
  cdxUltra3A_step1_of_ready_graft_env cdxUltra3A_graftEnvOfReady_via_p1Graft

theorem cdxUltra3A_hP1B_3A_uncond :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) :=
  p1bStep3_p181s3_hP1B_3A_of_step1_only cdxUltra3A_prop181_step1_uncond

theorem cdxUltra3A_hP1B_v3_uncond : Poincare4DModern.Core.hP1B_v3 :=
  p1bStep3_p181s3_hP1B_v3_of_step1_only cdxUltra3A_prop181_step1_uncond

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_prop181_step1_uncond
#print axioms Poincare4DModern.Core.cdxUltra3A_hP1B_3A_uncond
#print axioms Poincare4DModern.Core.cdxUltra3A_hP1B_v3_uncond
