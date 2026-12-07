import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_04C2_CloseProp181Step04D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04A3_CloseP3AndAssemblyK2_4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S2P1_03_CloseEmbeddedP1AndStep2K1_4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_05C_CloseProp181Step3Uncond4D

/-!
# Pillar 1B Direct V2 Step 3 — Live Integration & Final-Closure Staging (`07_CloseHP1B_4D`)
(`OAI_SwarmP1BDirect_Step3_Sub1DClose_07_CloseHP1B_4D`)

Live Pillar B (`3A` / `hP1B_v3`) integration endpoint wiring every unconditionally closed
BKKPR Proposition 18.1 stage directly into `p1bStep3_prop181_*_of_steps0123`:
- **Step 0** (`k = 0`, closed): `routeB_prop181_step0_precontractDuals_uncond`
- **Step 1** (`k = 2`, live): `step3_prop181_step1_of_two_pieces` (`P₁_v2`, `P₂_v2`)
- **Step 2** (`k = 1`, live): `p1bStep3_p181s3_step2_of_P2_only` (`P2`)
- **Step 3** (`k = 0`, closed): `p1bStep3_sub1D_prop181_step3_uncond`

Exports:
1. `p1bStep3_sub1D_step3Sub1_of_step1_and_step2` & `p1bStep3_sub1D_hP1B_v3_of_step1_and_step2`
   (stage-level reductions ready for immediate drop-in of unconditional Step 1 and Step 2).
2. **`p1bStep3_sub1D_step3Sub1_of_three_pieces`**: reduces literal `hP1B_3A`
   (`P1BDirectV2Step3Sub1_PrecontractAndSeparate (fun ... => True) (fun ... => True)`, matching
   `Frontier_Swarm_V10` / `Poincare4DTopological.lean` verbatim) to the exact 3 remaining
   Pillar B pieces (`Step1 P₁_v2`, `Step1 P₂_v2`, `Step2 P2`).
3. **`p1bStep3_sub1D_step3_of_three_pieces`** & **`p1bStep3_sub1D_hP1B_v3_of_three_pieces`**:
   reduces `P1BDirectV2Step3` and frozen `Poincare4DModern.Core.hP1B_v3` (actively wiring
   unconditionally closed `1A + 1B + 2A + 2B + 3B + 3A.Step0 + 3A.Step3 + 3A.Step1.P3 + 3A.Step2.P1`)
   to the exact 3 remaining Pillar B pieces.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

/-- Stage-level Pillar B `3A` reduction wiring unconditionally closed Step 0 and Step 3. -/
theorem p1bStep3_sub1D_step3Sub1_of_step1_and_step2
    (hStep1 : P1BStep3Prop181_Step1_Half1Height2AndR6Minus)
    (hStep2 : P1BStep3Prop181_Step2_MinusFillsG7) :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) :=
  p1bStep3_prop181_step3Sub1_of_steps0123
    routeB_prop181_step0_precontractDuals_uncond
    hStep1
    hStep2
    p1bStep3_sub1D_prop181_step3_uncond

/-- Stage-level `P1BDirectV2Step3` reduction wiring unconditionally closed Step 0 and Step 3. -/
theorem p1bStep3_sub1D_step3_of_step1_and_step2
    (hStep1 : P1BStep3Prop181_Step1_Half1Height2AndR6Minus)
    (hStep2 : P1BStep3Prop181_Step2_MinusFillsG7) :
    P1BDirectV2Step3 :=
  p1bStep3_prop181_step3_of_steps0123
    routeB_prop181_step0_precontractDuals_uncond
    hStep1
    hStep2
    p1bStep3_sub1D_prop181_step3_uncond

/-- Stage-level `Poincare4DModern.Core.hP1B_v3` reduction wiring unconditionally closed
`1A + 1B + 2A + 2B + 3B + Step0 + Step3`. -/
theorem p1bStep3_sub1D_hP1B_v3_of_step1_and_step2
    (hStep1 : P1BStep3Prop181_Step1_Half1Height2AndR6Minus)
    (hStep2 : P1BStep3Prop181_Step2_MinusFillsG7) :
    Poincare4DModern.Core.hP1B_v3 :=
  p1bStep3_prop181_hP1B_v3_of_steps0123
    routeB_prop181_step0_precontractDuals_uncond
    hStep1
    hStep2
    p1bStep3_sub1D_prop181_step3_uncond

/-- **3-Piece Reduction of Literal `hP1B_3A`** (matching `Frontier_Swarm_V10` /
`Poincare4DTopological.lean` verbatim): eliminates `Step 0`, `Step 1 P3`, `Step 2 P1`, and `Step 3`
unconditionally! -/
theorem p1bStep3_sub1D_step3Sub1_of_three_pieces
    (hS1P1 : P1BStep3Step1Piece1V2_MinusR6AndDuals)
    (hS1P2 : P1BStep3Step1Piece2V2_PlusCapsToHeight4AvoidSclean)
    (hS2P2 : P1BStep3Step2_P2_SpliceClearFinalizeOnTwisted) :
    P1BDirectV2Step3Sub1_PrecontractAndSeparate
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => True) :=
  p1bStep3_sub1D_step3Sub1_of_step1_and_step2
    (step3_prop181_step1_of_two_pieces hS1P1 hS1P2)
    (p1bStep3_p181s3_step2_of_P2_only hS2P2)

/-- **3-Piece Reduction of `P1BDirectV2Step3`**. -/
theorem p1bStep3_sub1D_step3_of_three_pieces
    (hS1P1 : P1BStep3Step1Piece1V2_MinusR6AndDuals)
    (hS1P2 : P1BStep3Step1Piece2V2_PlusCapsToHeight4AvoidSclean)
    (hS2P2 : P1BStep3Step2_P2_SpliceClearFinalizeOnTwisted) :
    P1BDirectV2Step3 :=
  p1bStep3_sub1D_step3_of_step1_and_step2
    (step3_prop181_step1_of_two_pieces hS1P1 hS1P2)
    (p1bStep3_p181s3_step2_of_P2_only hS2P2)

/-- **3-Piece Reduction of Frozen `Poincare4DModern.Core.hP1B_v3`** (actively wiring ALL
unconditionally closed Pillar 1B pieces: `1A + 1B + 2A + 2B + 3B + Step0 + Step1.P3 + Step2.P1 + Step3`)! -/
theorem p1bStep3_sub1D_hP1B_v3_of_three_pieces
    (hS1P1 : P1BStep3Step1Piece1V2_MinusR6AndDuals)
    (hS1P2 : P1BStep3Step1Piece2V2_PlusCapsToHeight4AvoidSclean)
    (hS2P2 : P1BStep3Step2_P2_SpliceClearFinalizeOnTwisted) :
    Poincare4DModern.Core.hP1B_v3 :=
  p1bStep3_sub1D_hP1B_v3_of_step1_and_step2
    (step3_prop181_step1_of_two_pieces hS1P1 hS1P2)
    (p1bStep3_p181s3_step2_of_P2_only hS2P2)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_sub1D_step3Sub1_of_step1_and_step2
#print axioms Poincare4DModern.Core.p1bStep3_sub1D_step3_of_step1_and_step2
#print axioms Poincare4DModern.Core.p1bStep3_sub1D_hP1B_v3_of_step1_and_step2
#print axioms Poincare4DModern.Core.p1bStep3_sub1D_step3Sub1_of_three_pieces
#print axioms Poincare4DModern.Core.p1bStep3_sub1D_step3_of_three_pieces
#print axioms Poincare4DModern.Core.p1bStep3_sub1D_hP1B_v3_of_three_pieces
