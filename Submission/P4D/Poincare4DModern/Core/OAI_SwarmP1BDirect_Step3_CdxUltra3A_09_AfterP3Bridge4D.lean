import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_07_RemainingKernelBridge4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_13_CloseRichP3_4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true

noncomputable section
noncomputable section

namespace Poincare4DModern.Core

/-- The concrete-slot one-handle kernel is now available from the independent
P3 lane, using the finite driver. -/
theorem cdxUltra3A_oneHandleKernel_uncond : CdxUltra3AOneHandleKernel := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 hCol S0 P0 P1
  exact cdxS1_rich_oneHandleClear P1 hCol

theorem cdxUltra3A_clearSrawRich_uncond : P1BStep3P181S3_S1_ClearSrawRich :=
  cdxUltra3A_richClear_of_localKernel cdxUltra3A_oneHandleKernel_uncond

/-- Exact remaining two-input reduction; the Step-1 target remains frozen. -/
theorem cdxUltra3A_prop181_step1_of_piece1_and_tube
    (hP1 : P1BStep3P181S3_S1_Piece1Rich)
    (hTube : P1BStep3CdxUltra3A_RichTubeEmbeddedCaps) :
    P1BStep3Prop181_Step1_Half1Height2AndR6Minus :=
  cdxUltra3A_prop181_step1_of_remaining_kernels hP1 cdxUltra3A_oneHandleKernel_uncond hTube

theorem cdxUltra3A_hP1B_3A_of_piece1_and_tube
    (hP1 : P1BStep3P181S3_S1_Piece1Rich)
    (hTube : P1BStep3CdxUltra3A_RichTubeEmbeddedCaps) :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) :=
  p1bStep3_p181s3_hP1B_3A_of_step1_only
    (cdxUltra3A_prop181_step1_of_piece1_and_tube hP1 hTube)

theorem cdxUltra3A_hP1B_v3_of_piece1_and_tube
    (hP1 : P1BStep3P181S3_S1_Piece1Rich)
    (hTube : P1BStep3CdxUltra3A_RichTubeEmbeddedCaps) :
    Poincare4DModern.Core.hP1B_v3 :=
  p1bStep3_p181s3_hP1B_v3_of_step1_only
    (cdxUltra3A_prop181_step1_of_piece1_and_tube hP1 hTube)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS1_rich_oneHandleClear
#print axioms Poincare4DModern.Core.cdxS1_clearSrawRich_uncond
#print axioms Poincare4DModern.Core.cdxUltra3A_oneHandleKernel_uncond
#print axioms Poincare4DModern.Core.cdxUltra3A_clearSrawRich_uncond
#print axioms Poincare4DModern.Core.cdxUltra3A_prop181_step1_of_piece1_and_tube
#print axioms Poincare4DModern.Core.cdxUltra3A_hP1B_3A_of_piece1_and_tube
#print axioms Poincare4DModern.Core.cdxUltra3A_hP1B_v3_of_piece1_and_tube
