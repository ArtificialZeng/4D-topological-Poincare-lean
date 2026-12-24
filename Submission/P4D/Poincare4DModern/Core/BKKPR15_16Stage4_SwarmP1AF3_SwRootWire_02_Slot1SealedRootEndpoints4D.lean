import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_01_EndgameRootAdapters4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_03B_CloseHP1A_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S24C_07_CloseSub24HP1A_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Root Integration — Module 02: Unconditional Slot-1 (`Sub2.4`) Closure into Frozen `hP1A_v3`
(`BKKPR15_16Stage4_SwarmP1AF3_SwRootWire_02_Slot1SealedRootEndpoints4D`)

Independently verifies and integrates BOTH newly compiled unconditional Slot-1 (`Sub2.4`) closures:
- **`Sub24Prot_03B_CloseHP1A_4D`** (`sub24Prot_exists_monotone_S1_and_sep_avoiding` +
  `sub24Prot_hP1A_v3_of_v15_caseA_and_joint`), and
- **`S24C_07_CloseSub24HP1A_4D`** (`s24c_07_exists_sub24_stage1_and_sep` +
  `s24c_07_hP1A_v3_of_sub25V3`),

completely eliminating **Slot 1 (`Sub2.4`)** at `k = 0` from untouched frozen
`Poincare4DModern.Core.hP1A_v3` (which feeds `Frontier_Swarm_V15.poincare_4d_topological_of_one_pillar_hP1A_SwarmV15`
with ZERO Pillar-1B assumptions and ZERO edits to frozen `Inv2` or `Poincare4DTopological.lean`):

1. `swRootWire_sub24MonotoneAngularSupply_uncond : SwRootWireSub24MonotoneAngularSupply`
   (unconditionally supplies `V0Stage1ClearV3_ClosedLoc ε (Z_core ∪ cdxUltra25B_angularReserveUnion Qv) S1`
   + `Sub24ProtStage1HalfwayNeck Qv hLift S1` + `Nonempty (Extra05Round1SeparatedCapsV2 ...)` at `k = 0`).
2. `swRootWire_hP1A_v3_of_halfwayAngularSub25`:
   **1-leaf endgame target** `SwRootWireSub25ClosedLocHalfwayAngularReserve → Poincare4DModern.Core.hP1A_v3`
   (NO all-Case-A restriction! Direct consumer for `SwBBPush_*` / `SwCaseAAlt_*` BKKPR Prop. 16.2
   Fig. 15.6/16.12 exterior Stage-1 shell tubing!).
3. `swRootWire_hP1A_v3_of_angularSub25` & `swRootWire_hP1A_v3_of_sub25ClosedLoc`:
   1-leaf generalized mixed-partner endpoints without needing `Sub24ProtStage1HalfwayNeck`.
4. `swRootWire_hP1A_v3_of_v15_slots23_via_sub24Prot` & `swRootWire_hP1A_v3_of_v15_slots23_via_s24c07`:
   TWO independent unconditional Slot-1-free bridges `(V0D03StageAwareCaseAChoice_ClosedLoc,
   V0D04JointCaseAR2BV3AndChildB) → Poincare4DModern.Core.hP1A_v3`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- **UNCONDITIONAL SLOT 1 (`Sub2.4`) + PRE-STAGE-1 ANGULAR RESERVE + HALFWAY NECK (`k = 0`)**:
Instantiates `Sub24Prot_03B.sub24Prot_exists_monotone_S1_and_sep_avoiding` at
`Z_user = cdxUltra25B_angularReserveUnion Qv` via `CdxUltra25B_77.cdxUltra25B_angularReserveUnion_admissible`,
permanently closing Slot 1 with full BKKPR Prop. 16.2 donor-reserve & `outer_collar_eq` compatibility! -/
theorem swRootWire_sub24MonotoneAngularSupply_uncond : SwRootWireSub24MonotoneAngularSupply := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨hAng_cl, hAng_whit, hAng_col⟩ :=
    cdxUltra25B_angularReserveUnion_admissible Qv hLift hEx.toFull
  exact sub24Prot_exists_monotone_S1_and_sep_avoiding η_fill Qv hLift hEx
    (cdxUltra25B_angularReserveUnion Qv) hAng_cl hAng_whit hAng_col

/-- **1-LEAF ENDGAME ROOT TARGET (WITH HALFWAY NECK + ANGULAR RESERVE, NO ALL-CASE-A)**:
Plugs directly into `Frontier_Swarm_V15.poincare_4d_topological_of_one_pillar_hP1A_SwarmV15`! -/
theorem swRootWire_hP1A_v3_of_halfwayAngularSub25
    (h25 : SwRootWireSub25ClosedLocHalfwayAngularReserve) :
    Poincare4DModern.Core.hP1A_v3 :=
  swRootWire_hP1A_v3_of_monotoneAngularSupply_and_halfwaySub25
    swRootWire_sub24MonotoneAngularSupply_uncond h25

/-- **1-LEAF ENDGAME ROOT TARGET (WITH ANGULAR RESERVE, NO ALL-CASE-A, NO HALFWAY NECK REQUIRED)**. -/
theorem swRootWire_hP1A_v3_of_angularSub25
    (h25 : SwRootWireSub25ClosedLocAngularReserve) :
    Poincare4DModern.Core.hP1A_v3 :=
  swRootWire_hP1A_v3_of_monotoneAngularSupply_and_sub25
    swRootWire_sub24MonotoneAngularSupply_uncond h25

/-- **1-LEAF ENDGAME ROOT TARGET (GENERALIZED `ClosedLoc` `Sub2.5`, NO ALL-CASE-A)**. -/
theorem swRootWire_hP1A_v3_of_sub25ClosedLoc
    (h25 : SwRootWireSub25ClosedLoc) :
    Poincare4DModern.Core.hP1A_v3 :=
  swRootWire_hP1A_v3_of_angularSub25 (swRootWire_sub25ClosedLocAngularReserve_of_closedLoc h25)

/-- **2-SLOT V15 ENDGAME ROOT TARGET VIA `Sub24Prot_03B` (SLOT 1 100% CLOSED AT `k = 0`)**:
Reduces untouched frozen `Poincare4DModern.Core.hP1A_v3` to ONLY V15 Slots 2 & 3! -/
theorem swRootWire_hP1A_v3_of_v15_slots23_via_sub24Prot
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc)
    (hJoint : V0D04JointCaseAR2BV3AndChildB) :
    Poincare4DModern.Core.hP1A_v3 :=
  sub24Prot_hP1A_v3_of_v15_caseA_and_joint hCaseA hJoint

/-- **INDEPENDENT 2-SLOT V15 ENDGAME ROOT TARGET VIA `S24C_07` (SLOT 1 100% CLOSED AT `k = 0`)**:
Second independent Slot-1-free reduction of untouched frozen `Poincare4DModern.Core.hP1A_v3` to ONLY
V15 Slots 2 & 3, routed through `S24C_07.s24c_07_exists_sub24_stage1_and_sep`! -/
theorem swRootWire_hP1A_v3_of_v15_slots23_via_s24c07
    (hCaseA : V0D03StageAwareCaseAChoice_ClosedLoc)
    (hJoint : V0D04JointCaseAR2BV3AndChildB) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine sub24Prot_hP1A_v3_of_torusExtraBodyDisc ?_
  classical
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨oc, probe, ε, hε_bounds, hε_capA, S1, hClearV3_CL, hSep⟩ :=
    s24c_07_exists_sub24_stage1_and_sep η_fill Qv hLift hEx
  obtain ⟨sep', hSelA⟩ :=
    hCaseA η_fill Qv hLift hEx.toFull oc probe hε_bounds hε_capA S1 hClearV3_CL hSep
  obtain ⟨S2_r1, hInv2⟩ :=
    v0d04_sub25ClosedLoc_of_jointCaseAR2BV3AndChildB hJoint η_fill Qv hLift hEx.toFull oc probe
      hε_bounds hε_capA S1 hClearV3_CL sep' hSelA
  obtain ⟨ownProbe, hS1_own⟩ := hClearV3_CL.1.2.2.2
  obtain ⟨U⟩ :=
    v0_f3_sub3_v3_uncond η_fill Qv hLift hEx.toFull ownProbe S1 hS1_own
      hClearV3_CL.1.1.2.1 hClearV3_CL.1.1.2.2.1 hClearV3_CL.1.2.1 S2_r1 hInv2
  obtain ⟨S2', D_round2, hTor, hS2c⟩ :=
    swarmP1AExtra_sub4_round2ContractionSpheres_uncond η_fill S2_r1 U
  obtain ⟨A, hA_eq, hB_eq, ⟨hPieces⟩, hTight⟩ :=
    swarmP1AExtra_sub5_basisAttachments_uncond η_fill S1 S2'
  have hFresh :=
    swarmP1AExtra_sub6_freshDualData_uncond η_fill Qv S1 S2' A hA_eq hB_eq hPieces hTight D_round2 hTor hS2c
  exact ⟨S1.δ, S1.B, S1.ρ, S1.t, A, ⟨hPieces⟩, hFresh⟩

#print axioms swRootWire_sub24MonotoneAngularSupply_uncond
#print axioms swRootWire_hP1A_v3_of_halfwayAngularSub25
#print axioms swRootWire_hP1A_v3_of_angularSub25
#print axioms swRootWire_hP1A_v3_of_sub25ClosedLoc
#print axioms swRootWire_hP1A_v3_of_v15_slots23_via_sub24Prot
#print axioms swRootWire_hP1A_v3_of_v15_slots23_via_s24c07

end Poincare4DModern.Core
