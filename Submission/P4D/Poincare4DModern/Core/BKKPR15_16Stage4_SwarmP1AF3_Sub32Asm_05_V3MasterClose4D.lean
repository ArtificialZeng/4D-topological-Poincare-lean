import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_04C_Pass2BClose4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03C_Sub1ExtAndSub2V3Reduction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` V3 Dedicated Closer — Module 05: Unconditional `F3-Sub3` (`V3`) & 2-Leaf `hP1A_v3` Master Closure!
(`BKKPR15_16Stage4_SwarmP1AF3_Sub32Asm_05_V3MasterClose4D`)

Plugs our 100% self-contained unconditional `Sub32Asm_04C` closure directly into the unified Frontier #3
V3 interface (`V0_03C_Sub1ExtAndSub2V3Reduction4D`), **UNCONDITIONALLY CLOSING ATOMIC #2 (`F3-Sub3`)**:

1. **`sub32Asm_v0BdyV2Sub32FinWhitneyV3_Own_uncond : V0BdyV2Sub32FinWhitneyV3_Own SwarmP1AStage3ExtraFullPred`**
   — Unconditional closure (`k = 0`) of the unified V3 `Sub3.2` leaf!
2. **`sub32Asm_v0Sub3_round2ExactCoreUpdateV3_uncond : V0Sub3_Round2ExactCoreUpdateV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3`**
   — Unconditional closure (`k = 0`) of **ALL OF ATOMIC #2 (`F3-Sub3`)** (`Sub3.1` + `Sub3.2` + `Sub3.3` + `Sub3.4`)!
3. **`sub32Asm_hP1A_v3_of_sub2V3_uncondSub3 : V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 → Poincare4DModern.Core.hP1A_v3`**
   — Unconditionally eliminates BOTH `Sub1` AND `Sub3` from untouched frozen `Poincare4DModern.Core.hP1A_v3`!
4. **`sub32Asm_hP1A_v3_of_2_v3_leaves_extraFull : V0Sub2_4_Round1CapSeparation_V3 → V0Sub2_5_Stage2GropeResolution_V3 → Poincare4DModern.Core.hP1A_v3`**
   — Master **2-Leaf** Frontier #3 reduction directly to untouched frozen `Poincare4DModern.Core.hP1A_v3`
   (leaving ONLY `Sub2.4_V3` and `Sub2.5_V3`)!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with ZERO `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core.Sub32Asm

open Poincare4DModern.Core

/-- **UNCONDITIONAL (`k = 0`) CLOSURE OF UNIFIED V3 `Sub3.2` (`V0BdyV2Sub32FinWhitneyV3_Own`)**! -/
theorem sub32Asm_v0BdyV2Sub32FinWhitneyV3_Own_uncond :
    V0BdyV2Sub32FinWhitneyV3_Own SwarmP1AStage3ExtraFullPred :=
  fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift hFull ownProbe S1 hS1_own hTorNS hKind hExt S2_r1 W3 S' hCapClear =>
    sub32Asm_sub32V3_withOwnProbe_uncond η_fill Qv hLift hFull S1 hTorNS hKind hExt
      ⟨ownProbe, hS1_own⟩ S2_r1 W3 S' hCapClear

/-- **UNCONDITIONAL (`k = 0`) CLOSURE OF ALL OF ATOMIC #2 (`F3-Sub3`: `V0Sub3_Round2ExactCoreUpdateV3`)**! -/
theorem sub32Asm_v0Sub3_round2ExactCoreUpdateV3_uncond :
    V0Sub3_Round2ExactCoreUpdateV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  v0_sub3V3_extraFull_of_finWhitneySub32V3Own sub32Asm_v0BdyV2Sub32FinWhitneyV3_Own_uncond

/-- **1-Sublemma Reduction (`Sub2_V3 → hP1A_v3`)** — unconditionally plugs BOTH `Sub1` AND `Sub3` into
untouched frozen `Poincare4DModern.Core.hP1A_v3`! -/
theorem sub32Asm_hP1A_v3_of_sub2V3_uncondSub3
    (hSub2 : V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3) :
    Poincare4DModern.Core.hP1A_v3 :=
  v0_hP1A_v3_of_sub2V3_sub3V3_extraFull hSub2 sub32Asm_v0Sub3_round2ExactCoreUpdateV3_uncond

/-- **MASTER 2-LEAF REDUCTION (`Sub2.4_V3 + Sub2.5_V3 → Poincare4DModern.Core.hP1A_v3`)**:
Unconditionally plugs closed `Sub1`, `Sub2.1..2.3`, `Sub3.1..3.4`, and `Sub4..6` directly into
untouched frozen `Poincare4DModern.Core.hP1A_v3`! -/
theorem sub32Asm_hP1A_v3_of_2_v3_leaves_extraFull
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (h25 : V0Sub2_5_Stage2GropeResolution_V3) :
    Poincare4DModern.Core.hP1A_v3 :=
  v0_hP1A_v3_of_3_v3_leaves_extraFull h24 h25 sub32Asm_v0BdyV2Sub32FinWhitneyV3_Own_uncond

#print axioms sub32Asm_v0BdyV2Sub32FinWhitneyV3_Own_uncond
#print axioms sub32Asm_v0Sub3_round2ExactCoreUpdateV3_uncond
#print axioms sub32Asm_hP1A_v3_of_sub2V3_uncondSub3
#print axioms sub32Asm_hP1A_v3_of_2_v3_leaves_extraFull

end Poincare4DModern.Core.Sub32Asm
