import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_58_FinalPillarBSeal4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25Seal_02_HF3Sub2NoParBridge4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_07B2_CloseSub32AndF3Sub34D

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

/-- The exact frozen DET interface with Pillar B actually discharged.
Only the four concrete Pillar A hypotheses of V11 remain. -/
theorem cdxUltra3A_det_of_four_concrete_pillarA_leaves
    (hSub24_restore : Cdx24RestoreSeparatedCaps)
    (hSub25_body : Sub25SealConcreteBodyFactory sub25SealOutCorSpec)
    (hSub25_childA : Sub25SealConcreteChildAFactory sub25SealOutCorSpec)
    (hSub25_childB : Sub25SealConcreteChildBFactory sub25SealOutCorSpec) :
    TwoScaleGenuineSmoothCInfDETStatement :=
  twoScaleGenuineSmoothCInfDETStatement_of_v3
    (sub25Seal_hP1A_v3_of_restore_concreteSpec
      hSub24_restore hSub25_body hSub25_childA hSub25_childB)
    cdxUltra3A_hP1B_v3_uncond

/-- Alternative direct DET seam using the literal two remaining V3
Pillar A leaves, including any independently constructed actual Step-C
or linked Sub2.5 witness. -/
theorem cdxUltra3A_det_of_two_pillarA_v3_leaves
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (h25 : V0Sub2_5_Stage2GropeResolution_V3) :
    TwoScaleGenuineSmoothCInfDETStatement :=
  twoScaleGenuineSmoothCInfDETStatement_of_v3
    (s32c_hP1A_v3_of_2_sub2_leaves_extraFull h24 h25)
    cdxUltra3A_hP1B_v3_uncond

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_det_of_four_concrete_pillarA_leaves
#print axioms Poincare4DModern.Core.cdxUltra3A_det_of_two_pillarA_v3_leaves
