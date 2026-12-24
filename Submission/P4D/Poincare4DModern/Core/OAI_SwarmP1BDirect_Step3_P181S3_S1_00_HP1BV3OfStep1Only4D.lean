import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_04C2_CloseProp181Step04D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S2P2_02_CloseP2AndStep24D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_06_CloseProp181Step34D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — `hP1B_v3` Reduced to Prop. 18.1 Step 1 ONLY (`k = 1` Stage)
(`OAI_SwarmP1BDirect_Step3_P181S3_S1_00_HP1BV3OfStep1Only4D`)

Wires the THREE unconditionally closed BKKPR Prop. 18.1 stages:
- **Step 0** (`k = 0`, closed): `routeB_prop181_step0_precontractDuals_uncond`
- **Step 2** (`k = 0`, closed): `p1bStep3_p181s3_step2_uncond`
- **Step 3** (`k = 0`, closed): `p1bStep3_p181s3_step3_uncond`

directly into `p1bStep3_prop181_*_of_steps0123`, reducing literal `hP1B_3A`, `P1BDirectV2Step3`,
and frozen `Poincare4DModern.Core.hP1B_v3` to **Prop. 18.1 Step 1 ONLY**
(`P1BStep3Prop181_Step1_Half1Height2AndR6Minus`).

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

/-- Literal `hP1B_3A` reduced to Prop. 18.1 Step 1 ONLY (Steps 0, 2, 3 unconditionally closed). -/
theorem p1bStep3_p181s3_hP1B_3A_of_step1_only
    (hStep1 : P1BStep3Prop181_Step1_Half1Height2AndR6Minus) :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) :=
  p1bStep3_prop181_step3Sub1_of_steps0123
    routeB_prop181_step0_precontractDuals_uncond
    hStep1
    p1bStep3_p181s3_step2_uncond
    p1bStep3_p181s3_step3_uncond

/-- `P1BDirectV2Step3` reduced to Prop. 18.1 Step 1 ONLY (Steps 0, 2, 3 unconditionally closed). -/
theorem p1bStep3_p181s3_step3_of_step1_only
    (hStep1 : P1BStep3Prop181_Step1_Half1Height2AndR6Minus) :
    P1BDirectV2Step3 :=
  p1bStep3_prop181_step3_of_steps0123
    routeB_prop181_step0_precontractDuals_uncond
    hStep1
    p1bStep3_p181s3_step2_uncond
    p1bStep3_p181s3_step3_uncond

/-- Frozen `Poincare4DModern.Core.hP1B_v3` reduced to Prop. 18.1 Step 1 ONLY
(actively wiring unconditionally closed `1A + 1B + 2A + 2B + 3B + Step0 + Step2 + Step3`). -/
theorem p1bStep3_p181s3_hP1B_v3_of_step1_only
    (hStep1 : P1BStep3Prop181_Step1_Half1Height2AndR6Minus) :
    Poincare4DModern.Core.hP1B_v3 :=
  p1bStep3_prop181_hP1B_v3_of_steps0123
    routeB_prop181_step0_precontractDuals_uncond
    hStep1
    p1bStep3_p181s3_step2_uncond
    p1bStep3_p181s3_step3_uncond

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_p181s3_hP1B_3A_of_step1_only
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_step3_of_step1_only
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_hP1B_v3_of_step1_only
