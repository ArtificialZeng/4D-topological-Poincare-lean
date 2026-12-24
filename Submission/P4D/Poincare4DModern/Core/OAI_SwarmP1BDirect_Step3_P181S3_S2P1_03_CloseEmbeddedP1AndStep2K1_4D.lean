import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S2P1_02_TopDownAssembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2B_BdyTwistV2_P3A_02B_ClearOneGuardSet4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_06A_Step2OfEmbeddedP1AndP2_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Prop. 18.1 Step 2 Phase A Unconditional Closure
(`OAI_SwarmP1BDirect_Step3_P181S3_S2P1_03_CloseEmbeddedP1AndStep2K1_4D`)

Unconditionally closes **Step 2 Phase A** (`k = 1 → 0`) by wiring:
1. Compiled `OAI_SwarmP1BDirect_Step3_P181S3_S2P1_02_TopDownAssembly4D`
   (`p1bStep3_p181s3_s2p1_of_clearOneGuardSet`),
2. Compiled `OAI_SwarmP1BDirect_Step2B_BdyTwistV2_P3A_02B_ClearOneGuardSet4D`
   (`p3a_clear_height2Grope_guardSet_uncond`), and
3. Compiled `OAI_SwarmP1BDirect_Step3_Sub1DClose_06A_Step2OfEmbeddedP1AndP2_4D`
   (`p1bStep3_sub1D_step2_of_embeddedP1_and_P2`).

Exports:
- **`p1bStep3_p181s3_s2p1_clearOneGuardSet_uncond : P1BStep3P181S3_S2P1_ClearOneGuardSet`**
- **`p1bStep3_p181s3_s2p1_embeddedP1_uncond : P1BStep3P181S3_Step2_P1_EmbeddedCollarGuardClearCap`**
- **`p1bStep3_p181s3_sub1D_embeddedP1_uncond : P1BStep3Sub1D_Step2_P1_EmbeddedCollar`**
- **`p1bStep3_p181s3_step2_of_P2_only : P1BStep3Step2_P2_SpliceClearFinalizeOnTwisted → P1BStep3Prop181_Step2_MinusFillsG7`**
  (reducing all of BKKPR Prop. 18.1 Step 2 to the single remaining piece `P2`!).

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

/-- Unconditional closure of `P1BStep3P181S3_S2P1_ClearOneGuardSet` via compiled `P3A_02B`. -/
theorem p1bStep3_p181s3_s2p1_clearOneGuardSet_uncond :
    P1BStep3P181S3_S2P1_ClearOneGuardSet := by
  intro M _ _ _ _ orient K_obs g Φ G r_L δ_L
    hrL_lo hrL_lt1 hδL_pos hδL_small hCol_bij hCol_inj hCol_disj_in
    b_C C hGen Ω_G K_prot hΩ_open hΩ_obs hΩ_bdy hGuard_sub_Ω hKp_cl hKp_disj_guard hC_disj_Kp
  exact p3a_clear_height2Grope_guardSet_uncond orient G r_L δ_L
    hrL_lo hrL_lt1 hδL_pos hδL_small hCol_bij hCol_inj hCol_disj_in
    C hGen hΩ_open hΩ_obs hΩ_bdy hGuard_sub_Ω hKp_cl hKp_disj_guard hC_disj_Kp

/-- **UNCONDITIONAL CLOSURE (`k = 0`) of Step 2 Phase A (`P1BStep3P181S3_Step2_P1_EmbeddedCollarGuardClearCap`)**. -/
theorem p1bStep3_p181s3_s2p1_embeddedP1_uncond :
    P1BStep3P181S3_Step2_P1_EmbeddedCollarGuardClearCap :=
  p1bStep3_p181s3_s2p1_of_clearOneGuardSet p1bStep3_p181s3_s2p1_clearOneGuardSet_uncond

/-- **UNCONDITIONAL CLOSURE (`k = 0`) of `P1BStep3Sub1D_Step2_P1_EmbeddedCollar`**. -/
theorem p1bStep3_p181s3_sub1D_embeddedP1_uncond :
    P1BStep3Sub1D_Step2_P1_EmbeddedCollar :=
  p1bStep3_p181s3_s2p1_embeddedP1_uncond

/-- **Prop. 18.1 Step 2 Reduced to Single Piece `P2` (`k = 1`)**:
Eliminates Step 2 Phase A (`P1`) unconditionally! -/
theorem p1bStep3_p181s3_step2_of_P2_only
    (hP2 : P1BStep3Step2_P2_SpliceClearFinalizeOnTwisted) :
    P1BStep3Prop181_Step2_MinusFillsG7 :=
  p1bStep3_sub1D_step2_of_embeddedP1_and_P2 p1bStep3_p181s3_sub1D_embeddedP1_uncond hP2

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_p181s3_s2p1_clearOneGuardSet_uncond
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_s2p1_embeddedP1_uncond
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_sub1D_embeddedP1_uncond
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_step2_of_P2_only
