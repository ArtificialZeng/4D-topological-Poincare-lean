import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03C_Sub1ExtAndSub2V3Reduction4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_06B3_Pass2Stage2Close4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 Unified V3 Unconditional `F3-Sub3` Closure (`k = 0`)
(`BKKPR15_16Stage4_SwarmP1AF3_V0_03D_F3Sub3V3Close4D`)

Wires the unconditionally closed `ownProbe`-explicit `F3-Sub3` / `Sub3.2` theorem
(`BdyV2_06B3.bdyV2_sub32V3_withOwnProbe_uncond`, `bdyV2_f3_sub3_v3_withOwnProbe_uncond`, `k = 0`)
into the unified V3 Frontier #3 interface (`V0_03C`), unconditionally discharging:
1. **`v0_sub32V3_own_uncond : V0BdyV2Sub32FinWhitneyV3_Own SwarmP1AStage3ExtraFullPred`** (`k = 0`!),
2. **`v0_f3_sub3_v3_uncond : V0Sub3_Round2ExactCoreUpdateV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3`** (`k = 0`!),
3. **`v0_hP1A_v3_of_sub2V3_extraFull`**: eliminates atomic `hF3_sub3` from `Poincare4DModern.Core.hP1A_v3`
   (leaving ONLY `hF3_sub2` across all of Pillar 1A!),
4. **`v0_hP1A_v3_of_2_v3_leaves_extraFull`**: eliminates leaf `h32` from `Poincare4DModern.Core.hP1A_v3`
   (leaving ONLY `h24 : V0Sub2_4_Round1CapSeparation_V3` and `h25 : V0Sub2_5_Stage2GropeResolution_V3`!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

/-- **UNCONDITIONAL (`k = 0`) CLOSURE OF `V0BdyV2Sub32FinWhitneyV3_Own SwarmP1AStage3ExtraFullPred`**!
Eliminates the `Sub3.2` leaf across the entire unified V3 Frontier #3 pipeline. -/
theorem v0_sub32V3_own_uncond :
    V0BdyV2Sub32FinWhitneyV3_Own SwarmP1AStage3ExtraFullPred :=
  fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift hFull ownProbe S1 hS1_own hTorNS hKind hExt S2_r1 W3 S' hCapClear =>
    bdyV2_sub32V3_withOwnProbe_uncond η_fill Qv hLift hFull S1 hTorNS hKind hExt
      ⟨ownProbe, hS1_own⟩ S2_r1 W3 S' hCapClear

/-- **UNCONDITIONAL (`k = 0`) CLOSURE OF `V0Sub3_Round2ExactCoreUpdateV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3`**!
Eliminates Atomic #2 (`F3-Sub3`) across the entire 4D topological Poincaré pipeline. -/
theorem v0_f3_sub3_v3_uncond :
    V0Sub3_Round2ExactCoreUpdateV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3 :=
  fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift hFull ownProbe S1 hS1_own hTorNS hKind hExt S2_r1 hInv =>
    bdyV2_f3_sub3_v3_withOwnProbe_uncond η_fill Qv hLift hFull S1 hTorNS hKind hExt
      ⟨ownProbe, hS1_own⟩ S2_r1 hInv

/-- **1-Atomic Unified V3 Pillar 1A Reduction (`hF3_sub2` ONLY → Untouched Frozen `Poincare4DModern.Core.hP1A_v3`)**! -/
theorem v0_hP1A_v3_of_sub2V3_extraFull
    (hSub2 : V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3) :
    Poincare4DModern.Core.hP1A_v3 :=
  v0_hP1A_v3_of_sub2V3_sub3V3_extraFull hSub2 v0_f3_sub3_v3_uncond

/-- **2-Leaf Unified V3 Pillar 1A Reduction (`h24 + h25` ONLY → Untouched Frozen `Poincare4DModern.Core.hP1A_v3`)**! -/
theorem v0_hP1A_v3_of_2_v3_leaves_extraFull
    (h24 : V0Sub2_4_Round1CapSeparation_V3)
    (h25 : V0Sub2_5_Stage2GropeResolution_V3) :
    Poincare4DModern.Core.hP1A_v3 :=
  v0_hP1A_v3_of_3_v3_leaves_extraFull h24 h25 v0_sub32V3_own_uncond

#print axioms v0_sub32V3_own_uncond
#print axioms v0_f3_sub3_v3_uncond
#print axioms v0_hP1A_v3_of_sub2V3_extraFull
#print axioms v0_hP1A_v3_of_2_v3_leaves_extraFull

end Poincare4DModern.Core
