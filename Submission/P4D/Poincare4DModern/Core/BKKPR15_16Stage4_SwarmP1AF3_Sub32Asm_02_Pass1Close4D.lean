import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_01_Assembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B4B2_Pass1Stage1Clear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` V3 Dedicated Closer — Module 02: Unconditional Closure of `P₂` (Pass-1 Stage-1 Clear)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_02_Pass1Close4D`)

Eliminates `Sub32AsmP2_Pass1Stage1Clear` unconditionally via compiled
`R2B_05B4B2.r2b_stepC_pass1_clear_stage1_nobB`, reducing:
- `Sub32AsmV3Sub32WithOwnProbe` / `Sub32AsmV3Sub3WithOwnProbe` from `k = 3` to **`k = 2`** (`P₃, P₄`),
- `V0BdyV2Sub32FinWhitneyV3` / `V0Sub3_Round2ExactCoreUpdateExt` from `k = 4` to **`k = 3`** (`P₁, P₃, P₄`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core.Sub32Asm

/-- **Unconditional Closure of `P₂` (`sub32Asm_P2_pass1Stage1Clear_uncond`)**:
discharges `Sub32AsmP2_Pass1Stage1Clear` directly from `R2B_05B4B2.r2b_stepC_pass1_clear_stage1_nobB`. -/
theorem sub32Asm_P2_pass1Stage1Clear_uncond : Sub32AsmP2_Pass1Stage1Clear :=
  fun _η_fill _M _ _ _ _ _r _K _ι _P Qv hLift hCorner_pw ownProbe S1 hS1_own hTorNS hKind hExt
      S2_r1 W S' hCapClear p₀ _ρ_c hρc0 hρc1 _Φ_col hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
      _f₀ hf₀_cont hf₀_bdry hf₀_disj hf₀_shell =>
    r2b_stepC_pass1_clear_stage1_nobB Qv hLift hCorner_pw ownProbe S1 hS1_own hTorNS hKind hExt
      S2_r1 W S' hCapClear p₀ hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_disj hΦ_shell
      hf₀_cont hf₀_bdry hf₀_disj hf₀_shell

/-- Reduced `ownProbe`-explicit `Sub3.2` assembly (`k = 2`: only `P₃, P₄` remain). -/
theorem sub32V3_withOwnProbe_of_P3_P4
    (hP3 : Sub32AsmP3_Pass2AGAClear)
    (hP4 : Sub32AsmP4_Pass2BGBOnePassClear) :
    Sub32AsmV3Sub32WithOwnProbe SwarmP1AStage3ExtraFullPred :=
  sub32V3_withOwnProbe_of_pieces sub32Asm_P2_pass1Stage1Clear_uncond hP3 hP4

/-- Reduced `ownProbe`-explicit `F3-Sub3` assembly (`k = 2`: only `P₃, P₄` remain). -/
theorem f3_sub3_v3_withOwnProbe_of_P3_P4
    (hP3 : Sub32AsmP3_Pass2AGAClear)
    (hP4 : Sub32AsmP4_Pass2BGBOnePassClear) :
    Sub32AsmV3Sub3WithOwnProbe SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  f3_sub3_v3_withOwnProbe_of_pieces sub32Asm_P2_pass1Stage1Clear_uncond hP3 hP4

/-- Reduced strict `V0_03B` `Sub3.2` assembly (`k = 3`: only `P₁, P₃, P₄` remain). -/
theorem sub32V3_of_P1_P3_P4
    (hP1 : Sub32AsmP1_OwnBaseProbeClear)
    (hP3 : Sub32AsmP3_Pass2AGAClear)
    (hP4 : Sub32AsmP4_Pass2BGBOnePassClear) :
    V0BdyV2Sub32FinWhitneyV3 SwarmP1AStage3ExtraFullPred :=
  sub32V3_of_pieces hP1 sub32Asm_P2_pass1Stage1Clear_uncond hP3 hP4

/-- Reduced strict `V0_03B` `F3-Sub3` assembly (`k = 3`: only `P₁, P₃, P₄` remain). -/
theorem f3_sub3_v3_of_P1_P3_P4
    (hP1 : Sub32AsmP1_OwnBaseProbeClear)
    (hP3 : Sub32AsmP3_Pass2AGAClear)
    (hP4 : Sub32AsmP4_Pass2BGBOnePassClear) :
    V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  f3_sub3_v3_of_pieces hP1 sub32Asm_P2_pass1Stage1Clear_uncond hP3 hP4

#print axioms sub32Asm_P2_pass1Stage1Clear_uncond
#print axioms sub32V3_withOwnProbe_of_P3_P4
#print axioms f3_sub3_v3_withOwnProbe_of_P3_P4
#print axioms sub32V3_of_P1_P3_P4
#print axioms f3_sub3_v3_of_P1_P3_P4

end Poincare4DModern.Core.Sub32Asm
