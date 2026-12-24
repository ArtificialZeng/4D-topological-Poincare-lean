import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B4B2_Pass1Stage1Clear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_03_Assembly_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` V3 — Module R2B_06A: Unconditional Closure of `Sub32Piece2_Pass1Stage1Clear` (`k: 3 → 2`)
(`BKKPR15_16Stage4_SwarmP1AF3_R2B_06A_Sub32Piece2Close4D`)

Discharges `Sub32V2_03_Assembly_4D.Sub32Piece2_Pass1Stage1Clear` unconditionally via
`R2B_05B4B2.r2b_stepC_pass1_clear_stage1_nobB`, dropping the master `Sub3.2` / `F3-Sub3` V3
assembly theorems from `k = 3` down to **`k = 2`** (`P₁ : Sub32Piece1_OwnBaseProbeClear` and
`P₃ : Sub32Piece3_Pass2Stage2Clear`)!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

/-- **Unconditional Closure of `Sub32Piece2_Pass1Stage1Clear`** (`k: 3 → 2`!):
Directly instantiates `R2B_05B4B2.r2b_stepC_pass1_clear_stage1_nobB`. -/
theorem r2b_sub32Piece2_pass1Stage1Clear_uncond : Sub32Piece2_Pass1Stage1Clear := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hCorner_pw ownProbe S1 hS1_own hTorNS hKind hExt
    S2_r1 W S' hSph_capBdy p₀ ρ_c hρc0 hρc1 Φ_col hΦ_sm hΦ_inj hΦ_bij hΦ_disj_obs hΦ_shell
    f₀ hf₀_cont hf₀_bdry hf₀_disj hf₀_shell
  exact r2b_stepC_pass1_clear_stage1_nobB Qv hLift hCorner_pw ownProbe S1 hS1_own hTorNS hKind hExt
    S2_r1 W S' hSph_capBdy p₀ hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj_obs hΦ_shell
    hf₀_cont hf₀_bdry hf₀_disj hf₀_shell

/-- **Master `Sub3.2` V3 Assembly Reduced to `k = 2` (`P₁, P₃`)**:
Eliminates `Sub32Piece2_Pass1Stage1Clear` unconditionally from `Sub32V2_03_Assembly_4D.sub32V3_of_pieces`. -/
theorem r2b_sub32V3_of_P1_P3
    (hP1 : Sub32Piece1_OwnBaseProbeClear)
    (hP3 : Sub32Piece3_Pass2Stage2Clear) :
    V0BdyV2Sub32FinWhitneyV3 SwarmP1AStage3ExtraFullPred :=
  sub32V3_of_pieces hP1 r2b_sub32Piece2_pass1Stage1Clear_uncond hP3

/-- **Master `F3-Sub3` V3 Assembly Reduced to `k = 2` (`P₁, P₃`)**:
Eliminates `Sub32Piece2_Pass1Stage1Clear` unconditionally from `Sub32V2_03_Assembly_4D.sub3V3_of_pieces`. -/
theorem r2b_sub3V3_of_P1_P3
    (hP1 : Sub32Piece1_OwnBaseProbeClear)
    (hP3 : Sub32Piece3_Pass2Stage2Clear) :
    V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  sub3V3_of_pieces hP1 r2b_sub32Piece2_pass1Stage1Clear_uncond hP3

#print axioms r2b_sub32Piece2_pass1Stage1Clear_uncond
#print axioms r2b_sub32V3_of_P1_P3
#print axioms r2b_sub3V3_of_P1_P3

end Poincare4DModern.Core
