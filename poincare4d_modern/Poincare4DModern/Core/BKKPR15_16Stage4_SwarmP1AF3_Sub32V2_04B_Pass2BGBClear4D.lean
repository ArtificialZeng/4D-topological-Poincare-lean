import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_04A_Pass2AGAClear4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_06C_Sub32Piece3Close4D

/-!
# Frontier #3 `Sub3.2` V3 — Module 04B: Unconditional `Sub3.2` & `F3-Sub3` Closure (`k_own = 0`, `k_strict = 1`)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub32V2_04B_Pass2BGBClear4D`)

Completes the `Sub32V2_*` closure chain by integrating compiled
`R2B_06C_Sub32Piece3Close4D` (`r2b_sub32Piece3B_pass2BGBClear_uncond`,
`r2b_sub32V3_withOwnProbe_uncond`, `r2b_sub3V3_withOwnProbe_uncond`) directly with
`Sub32V2_03_Assembly_4D` and `Sub32V2_04A_Pass2AGAClear4D`:

- `sub32_piece3B_pass2B_GB_clear_uncond : Sub32Piece3B_Pass2BGBClear` (**Pass 2B `GB` CLOSED!**)
- `sub32_piece3_pass2_uncond : Sub32Piece3_Pass2Stage2Clear` (**FULL Pass 2 `GA + GB` CLOSED!**)
- `sub32V3_of_P1 : Sub32Piece1_OwnBaseProbeClear → V0BdyV2Sub32FinWhitneyV3 SwarmP1AStage3ExtraFullPred` (`k = 1`)
- `sub3V3_of_P1 : Sub32Piece1_OwnBaseProbeClear → V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3` (`k = 1`)
- `sub32V3_withOwnProbe_uncond` & `sub3V3_withOwnProbe_uncond`: **UNCONDITIONAL (`k = 0`)**
  `ownProbe`-explicit `Sub3.2` and `F3-Sub3` closures!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

/-- **Unconditional Closure of `Sub32Piece3B_Pass2BGBClear`** (Pass 2B `GB`-only vertical-corridor clear). -/
theorem sub32_piece3B_pass2B_GB_clear_uncond : Sub32Piece3B_Pass2BGBClear :=
  r2b_sub32Piece3B_pass2BGBClear_uncond

/-- **Unconditional Closure of FULL `Sub32Piece3_Pass2Stage2Clear`** (Pass 2A `GA` + Pass 2B `GB`). -/
theorem sub32_piece3_pass2_uncond : Sub32Piece3_Pass2Stage2Clear :=
  sub32_pass2_of_pass2B_GB sub32_piece3B_pass2B_GB_clear_uncond

/-- **Master `Sub3.2` V3 Reduction to `k = 1`** (ONLY `P₁ : Sub32Piece1_OwnBaseProbeClear` remains). -/
theorem sub32V3_of_P1
    (hP1 : Sub32Piece1_OwnBaseProbeClear) :
    V0BdyV2Sub32FinWhitneyV3 SwarmP1AStage3ExtraFullPred :=
  sub32V3_of_P1_P3B hP1 sub32_piece3B_pass2B_GB_clear_uncond

/-- **Master `F3-Sub3` V3 Reduction to `k = 1`** (ONLY `P₁ : Sub32Piece1_OwnBaseProbeClear` remains). -/
theorem sub3V3_of_P1
    (hP1 : Sub32Piece1_OwnBaseProbeClear) :
    V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  sub3V3_of_P1_P3B hP1 sub32_piece3B_pass2B_GB_clear_uncond

/-- **UNCONDITIONAL (`k = 0`) `ownProbe`-Explicit `Sub3.2` Closure**. -/
theorem sub32V3_withOwnProbe_uncond :
    Sub32Asm.Sub32AsmV3Sub32WithOwnProbe SwarmP1AStage3ExtraFullPred :=
  r2b_sub32V3_withOwnProbe_uncond

/-- **UNCONDITIONAL (`k = 0`) `ownProbe`-Explicit `F3-Sub3` Closure**. -/
theorem sub3V3_withOwnProbe_uncond :
    Sub32Asm.Sub32AsmV3Sub3WithOwnProbe SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  r2b_sub3V3_withOwnProbe_uncond

#print axioms sub32_piece3B_pass2B_GB_clear_uncond
#print axioms sub32_piece3_pass2_uncond
#print axioms sub32V3_of_P1
#print axioms sub3V3_of_P1
#print axioms sub32V3_withOwnProbe_uncond
#print axioms sub3V3_withOwnProbe_uncond

end Poincare4DModern.Core
