import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_04D2_UncondClosure4D

/-!
# Frontier #3 `Sub2.4` Trimmed/Narrow-Shell Track — Final Unconditional Seal (`Sub24Trim_CloseRestore4D`)
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_CloseRestore4D`)

**MISSION COMPLETE (`CLI_F3_SUB24_TRIM_RESTORE`)**:
1. Formal Slot-1 attacker audit (`Sub24Trim_01A`): proves why universal post-hoc `∀ S1` /
   `Cdx24RestoreSeparatedCaps` is obstructed by non-monotone neck re-entry and non-admissibility of
   the exact closed parallel-torus guard.
2. **Unconditional Constructed-Witness Closure of Frontier #3 `Sub2.4` (`k = 0`)**:
   - `sub24Trim_exists_stage1_and_sep_uncond` (`Sub24Trim_04D2`): unconditionally constructs ONE
     protected two-shell Stage-1 handoff `S1` satisfying `V0Stage1ClearV3_ClosedLoc` together with
     **LITERAL** `Nonempty (Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)` (full all-parameter
     `V0ValidCapBV2.hCoreDisjPar`), bypassing universal `∀ S1` and `Cdx24RestoreSeparatedCaps`!
3. **Direct Untouched Frozen `Poincare4DModern.Core.hP1A_v3` Reductions (`Sub2.4` completely eliminated)**:
   - `sub24Trim_hP1A_v3_of_sub25`: reduces `Poincare4DModern.Core.hP1A_v3` to `Sub2.5` ONLY
     (`V0Sub2_5_Stage2GropeResolution_V3`),
   - `sub24Trim_hP1A_v3_of_v15_sub25_two`: reduces `Poincare4DModern.Core.hP1A_v3` to V15's 2
     `Sub2.5` slots (`V0D03StageAwareCaseAChoice_ClosedLoc`, `V0D04JointCaseAR2BV3AndChildB`),
   - `sub24Trim_hP1A_v3_of_v15_sub25_three`: reduces `Poincare4DModern.Core.hP1A_v3` to V15's 3
     `Sub2.5` slots (`V0D03StageAwareCaseAChoice_ClosedLoc`, `V0D04CaseABodyWithR2BChildASpecV3`,
     `V0D04SelectedCaseAChildBOnWideBodyV3`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

/-- **1-Slot Reduction of Untouched Frozen `hP1A_v3` (`Sub2.4` = `k = 0`)**:
Eliminates `Sub2.4` completely from Frontier #3, reducing `Poincare4DModern.Core.hP1A_v3` to
`V0Sub2_5_Stage2GropeResolution_V3` ONLY! -/
theorem sub24Trim_hP1A_v3_of_sub25
    (h25 : V0Sub2_5_Stage2GropeResolution_V3) :
    Poincare4DModern.Core.hP1A_v3 :=
  sub24Trim_hP1A_v3_of_existential_sub24_and_sub25
    sub24Prot_exists_v5_and_extraBodyDisc
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hEx => hEx.toFull)
    sub24Trim_exists_stage1_and_sep_uncond
    h25

/-- **2-Slot V15 Reduction of Untouched Frozen `hP1A_v3` (`Sub2.4` = `k = 0`)**:
Eliminates Slot #1 (`Sub2.4`) completely from `Frontier_Swarm_V15`, reducing
`Poincare4DModern.Core.hP1A_v3` to `(V0D03StageAwareCaseAChoice_ClosedLoc, V0D04JointCaseAR2BV3AndChildB)` ONLY! -/
theorem sub24Trim_hP1A_v3_of_v15_sub25_two
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc)
    (hJoint : V0D04JointCaseAR2BV3AndChildB) :
    Poincare4DModern.Core.hP1A_v3 :=
  sub24Trim_hP1A_v3_of_existential_sub24_and_v15_sub25
    sub24Prot_exists_v5_and_extraBodyDisc
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hEx => hEx.toFull)
    sub24Trim_exists_stage1_and_sep_uncond
    hCaseA hJoint

/-- **3-Slot V15 Reduction of Untouched Frozen `hP1A_v3` (`Sub2.4` = `k = 0`)**:
Eliminates Slot #1 (`Sub2.4`) completely from `Frontier_Swarm_V15`, reducing
`Poincare4DModern.Core.hP1A_v3` to `(V0D03StageAwareCaseAChoice_ClosedLoc,
V0D04CaseABodyWithR2BChildASpecV3, V0D04SelectedCaseAChildBOnWideBodyV3)` ONLY! -/
theorem sub24Trim_hP1A_v3_of_v15_sub25_three
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc)
    (hBodyR2BV3 : V0D04CaseABodyWithR2BChildASpecV3)
    (hChildB : V0D04SelectedCaseAChildBOnWideBodyV3) :
    Poincare4DModern.Core.hP1A_v3 :=
  sub24Trim_hP1A_v3_of_v15_sub25_two hCaseA
    (v0d04_jointCaseAR2BV3AndChildB_of_bodyR2BV3_and_childB hBodyR2BV3 hChildB)

#print axioms sub24Trim_exists_stage1_and_sep_uncond
#print axioms sub24Trim_hP1A_v3_of_sub25
#print axioms sub24Trim_hP1A_v3_of_v15_sub25_two
#print axioms sub24Trim_hP1A_v3_of_v15_sub25_three

end Poincare4DModern.Core
