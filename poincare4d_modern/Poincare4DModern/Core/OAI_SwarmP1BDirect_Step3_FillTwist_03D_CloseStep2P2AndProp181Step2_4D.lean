import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S2P2_02_CloseP2AndStep24D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_07_CloseHP1B_4D

/-!
# Pillar 1B Direct V2 Step 3 — Fill & Twist 03D:
# Prop. 18.1 Step 2 Unconditional Integration & Pillar B Reduction to Step 1 Only
(`OAI_SwarmP1BDirect_Step3_FillTwist_03D_CloseStep2P2AndProp181Step2_4D`)

Wires unconditionally closed BKKPR Proposition 18.1 Step 2 (`P181S3_S2P2_02.p1bStep3_p181s3_step2_uncond`,
alongside `FillTwist_02B`, `03B2b`, `03C2b2`, `03C2c`) directly into `Sub1DClose_07_CloseHP1B_4D`:
- **`p1bStep3_fillTwist_prop181_step2_uncond : P1BStep3Prop181_Step2_MinusFillsG7`** (`k = 0`)
- **`p1bStep3_fillTwist_step3Sub1_of_step1_only`**: literal `hP1B_3A` from Prop. 18.1 Step 1 ONLY
- **`p1bStep3_fillTwist_hP1B_v3_of_step1_only`**: frozen `Poincare4DModern.Core.hP1B_v3` from Step 1 ONLY
- **`p1bStep3_fillTwist_step3Sub1_of_step1_two_pieces`**: literal `hP1B_3A` from `(P₁_v2, P₂_v2)` ONLY
- **`p1bStep3_fillTwist_hP1B_v3_of_step1_two_pieces`**: frozen `Poincare4DModern.Core.hP1B_v3` from `(P₁_v2, P₂_v2)` ONLY

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

/-- Unconditional BKKPR Prop. 18.1 Step 2 (`k = 0`). -/
theorem p1bStep3_fillTwist_prop181_step2_uncond :
    P1BStep3Prop181_Step2_MinusFillsG7 :=
  p1bStep3_p181s3_step2_uncond

/-- **Literal `hP1B_3A` Reduced to Prop. 18.1 Step 1 ONLY (`Step 0 + Step 2 + Step 3` ALL CLOSED!)**. -/
theorem p1bStep3_fillTwist_step3Sub1_of_step1_only
    (hStep1 : P1BStep3Prop181_Step1_Half1Height2AndR6Minus) :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) :=
  p1bStep3_sub1D_step3Sub1_of_step1_and_step2 hStep1 p1bStep3_fillTwist_prop181_step2_uncond

/-- **Frozen `Poincare4DModern.Core.hP1B_v3` Reduced to Prop. 18.1 Step 1 ONLY (`3/4` of Prop. 18.1 CLOSED!)**. -/
theorem p1bStep3_fillTwist_hP1B_v3_of_step1_only
    (hStep1 : P1BStep3Prop181_Step1_Half1Height2AndR6Minus) :
    Poincare4DModern.Core.hP1B_v3 :=
  p1bStep3_sub1D_hP1B_v3_of_step1_and_step2 hStep1 p1bStep3_fillTwist_prop181_step2_uncond

/-- **Literal `hP1B_3A` Reduced to 2 Remaining Pillar B Pieces (`Step 1 P₁_v2` & `Step 1 P₂_v2`)**. -/
theorem p1bStep3_fillTwist_step3Sub1_of_step1_two_pieces
    (hS1P1 : P1BStep3Step1Piece1V2_MinusR6AndDuals)
    (hS1P2 : P1BStep3Step1Piece2V2_PlusCapsToHeight4AvoidSclean) :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) :=
  p1bStep3_sub1D_step3Sub1_of_three_pieces hS1P1 hS1P2 p1bStep3_p181s3_step2_close_P2

/-- **Frozen `Poincare4DModern.Core.hP1B_v3` Reduced to 2 Remaining Pillar B Pieces (`Step 1 P₁_v2` & `Step 1 P₂_v2`)**. -/
theorem p1bStep3_fillTwist_hP1B_v3_of_step1_two_pieces
    (hS1P1 : P1BStep3Step1Piece1V2_MinusR6AndDuals)
    (hS1P2 : P1BStep3Step1Piece2V2_PlusCapsToHeight4AvoidSclean) :
    Poincare4DModern.Core.hP1B_v3 :=
  p1bStep3_sub1D_hP1B_v3_of_three_pieces hS1P1 hS1P2 p1bStep3_p181s3_step2_close_P2

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_fillTwist_prop181_step2_uncond
#print axioms Poincare4DModern.Core.p1bStep3_fillTwist_step3Sub1_of_step1_only
#print axioms Poincare4DModern.Core.p1bStep3_fillTwist_hP1B_v3_of_step1_only
#print axioms Poincare4DModern.Core.p1bStep3_fillTwist_step3Sub1_of_step1_two_pieces
#print axioms Poincare4DModern.Core.p1bStep3_fillTwist_hP1B_v3_of_step1_two_pieces
