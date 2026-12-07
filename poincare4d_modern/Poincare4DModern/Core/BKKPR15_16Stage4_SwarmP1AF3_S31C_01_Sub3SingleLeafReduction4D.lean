import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_01C_Sub31V2Close4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03C4_Sub33SimultaneousClose4D

/-!
# Frontier #3 Stage-4 `Sub3` Single-Leaf Reduction (`Sub3.1_V2` + `Sub3.3_V2` + `Sub3.4_v2` CLOSED)
(`BKKPR15_16Stage4_SwarmP1AF3_S31C_01_Sub3SingleLeafReduction4D`)

Combines the unconditionally closed authoritative V2 `Sub3` leaves:
- `Sub3.1_V2`: `swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_extraCore_uncond` / `_extraFull_uncond`
  (`BKKPR15_16Stage4_SwarmP1AF3_V0_01C_Sub31V2Close4D`),
- `Sub3.3_V2`: `v6attack_sub3_3_simultaneousPushOffAndMoveV2_uncond`
  (`BKKPR15_16Stage4_SwarmP1AV6Attack_03C4_Sub33SimultaneousClose4D`),
- `Sub3.4_v2`: `swarmP1AF3_V0_sub3_4_coreUpdatePackaging_v2`
  (`BKKPR15_16Stage4_SwarmP1AF3_V0_01B_Sub3V2InterfaceAndReduction4D`),

reducing:
1. Full `F3-Sub3` (`P1AStage4Sub3_Round2ExactCoreUpdate _ V0CanonicalInv2V2`) to the single remaining
   leaf `Sub3.2` (`P1AExtraSub3_2_Round2TubedWhitneyDiscsV2_V2 _`), for both `ExtraCore` and
   `ExtraFull`.
2. Frozen end-to-end `Poincare4DModern.Core.hP1A_v3` to just two remaining leaves:
   `(Sub2 V2, Sub3.2 V2_V2)`, for both `ExtraCore` and `ExtraFull`.

Also verifies `#print axioms` strictly `[propext, Classical.choice, Quot.sound]` on `Sub3.1_V2`,
`Sub3.3_V2`, and all four single-leaf reductions.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

/-- **Single-Leaf `F3-Sub3` Reduction (`ExtraCore`, `V0CanonicalInv2V2`)**:
substitutes unconditionally closed `Sub3.1_V2` + `Sub3.3_V2` + `Sub3.4_v2`, leaving only
`Sub3.2` (`P1AExtraSub3_2_Round2TubedWhitneyDiscsV2_V2 SwarmP1AStage3ExtraCorePred`). -/
theorem swarmP1AF3_S31C_sub3_v2_extraCore_of_sub32
    (h32 : P1AExtraSub3_2_Round2TubedWhitneyDiscsV2_V2 SwarmP1AStage3ExtraCorePred) :
    P1AStage4Sub3_Round2ExactCoreUpdate SwarmP1AStage3ExtraCorePred V0CanonicalInv2V2 :=
  swarmP1AF3_V0_sub3_v2_extraCore_of_23 h32
    (v6attack_sub3_3_simultaneousPushOffAndMoveV2_uncond SwarmP1AStage3ExtraCorePred)

/-- **Single-Leaf `F3-Sub3` Reduction (`ExtraFull`, `V0CanonicalInv2V2`)**:
substitutes unconditionally closed `Sub3.1_V2` + `Sub3.3_V2` + `Sub3.4_v2`, leaving only
`Sub3.2` (`P1AExtraSub3_2_Round2TubedWhitneyDiscsV2_V2 SwarmP1AStage3ExtraFullPred`). -/
theorem swarmP1AF3_S31C_sub3_v2_extraFull_of_sub32
    (h32 : P1AExtraSub3_2_Round2TubedWhitneyDiscsV2_V2 SwarmP1AStage3ExtraFullPred) :
    P1AStage4Sub3_Round2ExactCoreUpdate SwarmP1AStage3ExtraFullPred V0CanonicalInv2V2 :=
  swarmP1AF3_V0_sub3_v2_extraFull_of_23 h32
    (v6attack_sub3_3_simultaneousPushOffAndMoveV2_uncond SwarmP1AStage3ExtraFullPred)

/-- **2-Leaf End-to-End `hP1A_v3` Reduction (`ExtraCore`)**:
reduces untouched frozen `Poincare4DModern.Core.hP1A_v3` strictly to `(Sub2 V2, Sub3.2 V2_V2)`. -/
theorem swarmP1AF3_S31C_hP1A_v3_of_sub2_sub32_extraCore
    (hSub2 : P1AStage4Sub2_Round1BranchHandoff SwarmP1AStage3ExtraCorePred V0CanonicalInv2V2)
    (h32 : P1AExtraSub3_2_Round2TubedWhitneyDiscsV2_V2 SwarmP1AStage3ExtraCorePred) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AF3_V0_hP1A_v3_of_sub2_sub32_sub33_extraCore hSub2 h32
    (v6attack_sub3_3_simultaneousPushOffAndMoveV2_uncond SwarmP1AStage3ExtraCorePred)

/-- **2-Leaf End-to-End `hP1A_v3` Reduction (`ExtraFull`)**:
reduces untouched frozen `Poincare4DModern.Core.hP1A_v3` strictly to `(Sub2 V2, Sub3.2 V2_V2)`. -/
theorem swarmP1AF3_S31C_hP1A_v3_of_sub2_sub32_extraFull
    (hSub2 : P1AStage4Sub2_Round1BranchHandoff SwarmP1AStage3ExtraFullPred V0CanonicalInv2V2)
    (h32 : P1AExtraSub3_2_Round2TubedWhitneyDiscsV2_V2 SwarmP1AStage3ExtraFullPred) :
    Poincare4DModern.Core.hP1A_v3 :=
  swarmP1AF3_V0_hP1A_v3_of_sub2_sub32_sub33_extraFull hSub2 h32
    (v6attack_sub3_3_simultaneousPushOffAndMoveV2_uncond SwarmP1AStage3ExtraFullPred)

#print axioms swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_extraCore_uncond
#print axioms swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_extraFull_uncond
#print axioms v6attack_sub3_3_simultaneousPushOffAndMoveV2_uncond
#print axioms swarmP1AF3_S31C_sub3_v2_extraCore_of_sub32
#print axioms swarmP1AF3_S31C_sub3_v2_extraFull_of_sub32
#print axioms swarmP1AF3_S31C_hP1A_v3_of_sub2_sub32_extraCore
#print axioms swarmP1AF3_S31C_hP1A_v3_of_sub2_sub32_extraFull

end Poincare4DModern.Core
