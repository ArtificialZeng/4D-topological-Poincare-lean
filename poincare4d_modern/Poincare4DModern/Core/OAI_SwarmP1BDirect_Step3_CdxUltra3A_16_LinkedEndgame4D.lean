import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_09_AfterP3Bridge4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_10_LinkedPiece1Bridge4D

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

/-- The exact Step-1 proposition reduces to the two remaining geometric
kernels: linked Piece-1 construction and the protected-cap tubing middle. -/
theorem cdxUltra3A_prop181_step1_of_linked_and_tube
    (hLinked : RouteBStep1LinkedP1)
    (hTube : P1BStep3CdxUltra3A_RichTubeEmbeddedCaps) :
    P1BStep3Prop181_Step1_Half1Height2AndR6Minus :=
  cdxUltra3A_prop181_step1_of_piece1_and_tube
    (cdxUltra3A_piece1Rich_of_linked hLinked) hTube

theorem cdxUltra3A_hP1B_3A_of_linked_and_tube
    (hLinked : RouteBStep1LinkedP1)
    (hTube : P1BStep3CdxUltra3A_RichTubeEmbeddedCaps) :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) :=
  p1bStep3_p181s3_hP1B_3A_of_step1_only
    (cdxUltra3A_prop181_step1_of_linked_and_tube hLinked hTube)

theorem cdxUltra3A_hP1B_v3_of_linked_and_tube
    (hLinked : RouteBStep1LinkedP1)
    (hTube : P1BStep3CdxUltra3A_RichTubeEmbeddedCaps) :
    Poincare4DModern.Core.hP1B_v3 :=
  p1bStep3_p181s3_hP1B_v3_of_step1_only
    (cdxUltra3A_prop181_step1_of_linked_and_tube hLinked hTube)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.routeB_split_handleEnv_to_h3Patch_and_liveSlot
#print axioms Poincare4DModern.Core.cdxUltra3A_prop181_step1_of_linked_and_tube
#print axioms Poincare4DModern.Core.cdxUltra3A_hP1B_3A_of_linked_and_tube
#print axioms Poincare4DModern.Core.cdxUltra3A_hP1B_v3_of_linked_and_tube
