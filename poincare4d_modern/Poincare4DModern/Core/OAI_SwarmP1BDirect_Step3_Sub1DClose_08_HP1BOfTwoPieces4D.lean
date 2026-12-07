import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_07_CloseHP1B_4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S2P2_02_CloseP2AndStep24D

/-!
# Pillar 1B Direct V2 Step 3 — 2-Piece `hP1B_v3` Reduction (`08_HP1BOfTwoPieces4D`)
(`OAI_SwarmP1BDirect_Step3_Sub1DClose_08_HP1BOfTwoPieces4D`)

Plugs unconditionally closed **BKKPR Proposition 18.1 Step 2 (`k = 0`)**
(`P181S3_S2P2_02_CloseP2AndStep24D.p1bStep3_p181s3_step2_uncond`) into compiled
`Step3_Sub1DClose_07_CloseHP1B_4D`, leaving **ONLY Step 1 (`k = 2`: `P1_v2` & `P2_v2`)** across
all of Pillar B (`1A + 1B + 2A + 2B + 3B + 3A.Step0 + 3A.Step2 + 3A.Step3 + 3A.Step1.P3` all
unconditionally closed!):

Exports:
1. `p1bStep3_sub1D_step3Sub1_of_step1_only` (`hP1B_3A` from `P1BStep3Prop181_Step1_Half1Height2AndR6Minus`),
2. `p1bStep3_sub1D_step3_of_step1_only` (`P1BDirectV2Step3` from `P1BStep3Prop181_Step1_Half1Height2AndR6Minus`),
3. `p1bStep3_sub1D_hP1B_v3_of_step1_only` (`Poincare4DModern.Core.hP1B_v3` from `P1BStep3Prop181_Step1_Half1Height2AndR6Minus`),
4. **`p1bStep3_sub1D_step3Sub1_of_two_pieces`**: exact `Frontier_Swarm_V10` / `Poincare4DTopological.lean`
   `hP1B_3A` type from ONLY `P1BStep3Step1Piece1V2_MinusR6AndDuals` and
   `P1BStep3Step1Piece2V2_PlusCapsToHeight4AvoidSclean`,
5. **`p1bStep3_sub1D_step3_of_two_pieces`**: `P1BDirectV2Step3` from ONLY Step 1 `P1_v2` & `P2_v2`,
6. **`p1bStep3_sub1D_hP1B_v3_of_two_pieces`**: frozen `Poincare4DModern.Core.hP1B_v3` from ONLY
   Step 1 `P1_v2` & `P2_v2`!
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

/-- **1-Stage Pillar B `3A` Reduction**: literal `hP1B_3A` from Step 1 alone (Step 0, Step 2,
and Step 3 all unconditionally discharged!). -/
theorem p1bStep3_sub1D_step3Sub1_of_step1_only
    (hStep1 : P1BStep3Prop181_Step1_Half1Height2AndR6Minus) :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) :=
  p1bStep3_sub1D_step3Sub1_of_step1_and_step2 hStep1 p1bStep3_p181s3_step2_uncond

/-- **1-Stage `P1BDirectV2Step3` Reduction**: `P1BDirectV2Step3` from Step 1 alone. -/
theorem p1bStep3_sub1D_step3_of_step1_only
    (hStep1 : P1BStep3Prop181_Step1_Half1Height2AndR6Minus) :
    P1BDirectV2Step3 :=
  p1bStep3_sub1D_step3_of_step1_and_step2 hStep1 p1bStep3_p181s3_step2_uncond

/-- **1-Stage Frozen `hP1B_v3` Reduction**: `Poincare4DModern.Core.hP1B_v3` from Step 1 alone. -/
theorem p1bStep3_sub1D_hP1B_v3_of_step1_only
    (hStep1 : P1BStep3Prop181_Step1_Half1Height2AndR6Minus) :
    Poincare4DModern.Core.hP1B_v3 :=
  p1bStep3_sub1D_hP1B_v3_of_step1_and_step2 hStep1 p1bStep3_p181s3_step2_uncond

/-- **2-Piece Reduction of Literal `hP1B_3A`** (matching `Frontier_Swarm_V10` /
`Poincare4DTopological.lean` verbatim): ONLY `Step 1 P1_v2` and `Step 1 P2_v2` remain across
all of Pillar B `3A`! -/
theorem p1bStep3_sub1D_step3Sub1_of_two_pieces
    (hS1P1 : P1BStep3Step1Piece1V2_MinusR6AndDuals)
    (hS1P2 : P1BStep3Step1Piece2V2_PlusCapsToHeight4AvoidSclean) :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) :=
  p1bStep3_sub1D_step3Sub1_of_three_pieces hS1P1 hS1P2 p1bStep3_p181s3_step2_close_P2

/-- **2-Piece Reduction of `P1BDirectV2Step3`**. -/
theorem p1bStep3_sub1D_step3_of_two_pieces
    (hS1P1 : P1BStep3Step1Piece1V2_MinusR6AndDuals)
    (hS1P2 : P1BStep3Step1Piece2V2_PlusCapsToHeight4AvoidSclean) :
    P1BDirectV2Step3 :=
  p1bStep3_sub1D_step3_of_three_pieces hS1P1 hS1P2 p1bStep3_p181s3_step2_close_P2

/-- **2-Piece Reduction of Frozen `Poincare4DModern.Core.hP1B_v3`** (actively wiring ALL
unconditionally closed Pillar 1B pieces: `1A + 1B + 2A + 2B + 3B + Step0 + Step1.P3 + Step2 + Step3`)! -/
theorem p1bStep3_sub1D_hP1B_v3_of_two_pieces
    (hS1P1 : P1BStep3Step1Piece1V2_MinusR6AndDuals)
    (hS1P2 : P1BStep3Step1Piece2V2_PlusCapsToHeight4AvoidSclean) :
    Poincare4DModern.Core.hP1B_v3 :=
  p1bStep3_sub1D_hP1B_v3_of_three_pieces hS1P1 hS1P2 p1bStep3_p181s3_step2_close_P2

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_sub1D_step3Sub1_of_step1_only
#print axioms Poincare4DModern.Core.p1bStep3_sub1D_step3_of_step1_only
#print axioms Poincare4DModern.Core.p1bStep3_sub1D_hP1B_v3_of_step1_only
#print axioms Poincare4DModern.Core.p1bStep3_sub1D_step3Sub1_of_two_pieces
#print axioms Poincare4DModern.Core.p1bStep3_sub1D_step3_of_two_pieces
#print axioms Poincare4DModern.Core.p1bStep3_sub1D_hP1B_v3_of_two_pieces
