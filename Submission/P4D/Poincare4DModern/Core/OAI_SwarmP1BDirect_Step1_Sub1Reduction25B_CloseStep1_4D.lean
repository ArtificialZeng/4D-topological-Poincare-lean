import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Sub1Reduction25B4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_L17_5_Close4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Sub5Contract4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Sub6ShellSep4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 — **UNCONDITIONAL CLOSURE** of `P1B-1A` (`P1BDirectV2Step1Sub1_Raise2To7`)
and ALL of `P1BDirectV2Step1` (`OAI_SwarmP1BDirect_Step1_Sub1Reduction25B_CloseStep1_4D`)

Assembles all six unconditionally closed Step 1A 2nd-level sublemmas under the 25B-hop control
diameter budget:
- `Sub1`: `step1A_sub1_initHeight2_uncond` (`OAI_SwarmP1BDirect_Step1_Sub1Init4D`)
- `Sub2 + Sub3`: `step1A_lemma17_4_uncond` (`OAI_SwarmP1BDirect_Step1_Sub2L17_4Close4D`)
- `Sub4` (25B): `step1A_sub4_l17_5_raiseBSide_25B` (`OAI_SwarmP1BDirect_Step1_L17_5_Close4D`)
- `Sub5` (25B, zero-hop): `step1A_sub5_contractSide_25B_uncond` (`OAI_SwarmP1BDirect_Step1_Sub5Contract4D`)
- `Sub6`: `step1A_sub6_shellSep9To7_uncond` (`OAI_SwarmP1BDirect_Step1_Sub6ShellSep4D`)

paired with unconditionally closed `P1B-1B` (`swarm_p1b_1B_contract7To5`), yielding:
- **`swarm_p1b_1A_raise2To7_uncond : Poincare4DModern.Core.P1BDirectV2Step1Sub1_Raise2To7`**
- **`swarm_p1b_step1_uncond : Poincare4DModern.Core.P1BDirectV2Step1`**
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

/-- **UNCONDITIONAL**: Pillar 1B Named Sublemma 1A (`P1BDirectV2Step1Sub1_Raise2To7`). -/
theorem swarm_p1b_1A_raise2To7_uncond : Poincare4DModern.Core.P1BDirectV2Step1Sub1_Raise2To7 :=
  swarm_p1bDirectV2_step1Sub1_of_sub456_25B
    step1A_sub4_l17_5_raiseBSide_25B
    step1A_sub5_contractSide_25B_uncond
    step1A_sub6_shellSep9To7_uncond

/-- **UNCONDITIONAL**: ALL of Pillar 1B Step 1 (`P1BDirectV2Step1` = `1A` + `1B`). -/
theorem swarm_p1b_step1_uncond : Poincare4DModern.Core.P1BDirectV2Step1 :=
  swarm_p1bDirectV2_step1_of_sub456_25B
    step1A_sub4_l17_5_raiseBSide_25B
    step1A_sub5_contractSide_25B_uncond
    step1A_sub6_shellSep9To7_uncond

#print axioms swarm_p1b_1A_raise2To7_uncond
#print axioms swarm_p1b_step1_uncond

end Poincare4DModern.Core
