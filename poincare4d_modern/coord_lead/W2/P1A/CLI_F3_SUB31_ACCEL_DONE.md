# CLI_F3_SUB31_ACCEL — Frontier #3 `Sub3.1` + `Sub3.2` + Full `F3-Sub3` Unconditional Closure Report

## Status: CLOSED (`exit 0`, 0 `sorry`, strictly `[propext, Classical.choice, Quot.sound]`)

Both **`Sub3.1`** (`P1AExtraSub3_1_SecondSphereFactoryV2_V2` + globally `b_A ∪ b_B`-clear `V0_02B` second spheres) AND auto-chained **`Sub3.2`** (`BdyV2Round2TubedWhitneyFamily`) + **Full `F3-Sub3`** (`SwarmRound2ExactCoreUpdateData`, assembling `Sub3.1 + Sub3.2 + Sub3.3 + Sub3.4`) are now **unconditionally closed (`k = 0`)** for **BOTH `SwarmP1AStage3ExtraCorePred` AND `SwarmP1AStage3ExtraFullPred`** — including `V0_03B`-native `V0Sub3_Round2ExactCoreUpdateExt _ S31CCanonicalInv2V4` and `V0_03C`-compatible uncurried `ownProbe`-explicit signatures.

---

## Compiled `S31C_*` Deliverables (All 9 Modules Built & Verified)

1. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_01_Sub3SingleLeafReduction4D.lean` (`.olean` verified)
   - Verified unconditional `Sub3.1_V2` (`V0_01C`) + `Sub3.3_V2` (`03C4`) + `Sub3.4_v2` (`V0_01B`) single-leaf reduction.
2. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_01A_BoxPushDiffeos4D.lean` (`.olean` verified)
   - Smooth 4D box-pushout diffeomorphism primitives.
3. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_02A_StageBCollarAndRawFill4D.lean` (`.olean` verified)
   - Exports `S31CStageBRawCollars` and `s31c_stage0_and_stageB_of_witness` (Stage-0 clean top caps, paired hits, pairwise-disjoint 4D collars, global clean strip homeomorphisms, and `(1/10)*R`-shell raw fills; directly reused by `Sub32Asm_01` and `S31C_03`).
4. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_02B_Stage2CorridorCommutator4D.lean` (`.olean` verified)
   - Exports `s31c_corridor_cylinder_commutator_cap_wide_sq`, `s31c_exists_parTorus_radial_corridor_cliffRhoSq_gt`, `s31c_stage2_seam_taylor_exit_4d`, `s31c_stage2_base_seam_corridor_cap_sq`.
5. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_02C1_ParTorusClearAndFlow4D.lean` (`.olean` verified)
   - Parallel-torus clearance and flow primitives.
6. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_02C2_Stage1Clear4D.lean` (`.olean` verified)
   - Exports `s31c_trimmed_chart_transverse_pushdown_cap`, `s31c_stage1_clear_retainedBase_one_nobB`, `s31c_stage1_clear_torus_one_nobB`, `s31c_clear_all_stage1_nobB`.
7. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_02C3A_Stage2AnchorAndSlideCaps4D.lean` (`.olean` verified)
   - Exports `s31c_stage1_str_negOrtho_cap_nobB`, `s31c_stage2_anchor_corridor_cap_sq`, `s31c_corridor_sq_collar_glue`, `s31c_stage2_base_slide_corridor_cap_sq`, `s31c_stage2_torus_slide_corridor_cap_sq`.
8. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_02D_StepDFinWhitney4D.lean` (`.olean` verified)
   - Exports `S31CSub32StepCHandoffFinWhitneyGen`, `S31CSub32StepCHandoffFinWhitney`, `s31c_sub32_bdyV2Round2TubedWhitneyFamilyGen_of_stepC_handoff`, `s31c_sub32_bdyV2Round2TubedWhitneyFamily_of_stepC_handoff` (directly reused by `Sub32Asm_01` and `S31C_03`), plus `s31c_sub3_extraCore_of_stepC_finWhitney_handoff` / `_extraFull_of_stepC_finWhitney_handoff`.
9. **`Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_03_CloseSub32AndF3Sub34D.lean`** (`.olean` verified — **FINAL UNCONDITIONAL CLOSURE MODULE**)

---

## Final Unconditional Closure Theorems (`S31C_03_CloseSub32AndF3Sub34D`)

### `Sub3.1` (`P1AExtraSub3_1_SecondSphereFactoryV2_V2`, re-exporting compiled `V0_01C`)
- `Poincare4DModern.Core.swarmP1AF3_S31C_sub31_extraCore_uncond : P1AExtraSub3_1_SecondSphereFactoryV2_V2 SwarmP1AStage3ExtraCorePred`
- `Poincare4DModern.Core.swarmP1AF3_S31C_sub31_extraFull_uncond : P1AExtraSub3_1_SecondSphereFactoryV2_V2 SwarmP1AStage3ExtraFullPred`

### `Sub3.2` (`BdyV2Round2TubedWhitneyFamily`, `k = 0` unconditional for BOTH `ExtraCore` & `ExtraFull`)
- `Poincare4DModern.Core.swarmP1AF3_S31C_sub32V3_withOwnProbe_extraCore_uncond : Sub32Asm.Sub32AsmV3Sub32WithOwnProbe SwarmP1AStage3ExtraCorePred`
- `Poincare4DModern.Core.swarmP1AF3_S31C_sub32V3_withOwnProbe_extraFull_uncond : Sub32Asm.Sub32AsmV3Sub32WithOwnProbe SwarmP1AStage3ExtraFullPred`
- `Poincare4DModern.Core.swarmP1AF3_S31C_sub32V3_own_extraCore_uncond` (exact uncurried defeq match to `V0_03C.V0BdyV2Sub32FinWhitneyV3_Own SwarmP1AStage3ExtraCorePred`)
- `Poincare4DModern.Core.swarmP1AF3_S31C_sub32V3_own_extraFull_uncond` (exact uncurried defeq match to `V0_03C.V0BdyV2Sub32FinWhitneyV3_Own SwarmP1AStage3ExtraFullPred`)

### Full `F3-Sub3` (`Sub3.1 + Sub3.2 + Sub3.3 + Sub3.4 → SwarmRound2ExactCoreUpdateData`, `k = 0` unconditional)
- `Poincare4DModern.Core.swarmP1AF3_S31C_sub3V3_withOwnProbe_extraCore_uncond : Sub32Asm.Sub32AsmV3Sub3WithOwnProbe SwarmP1AStage3ExtraCorePred V0CanonicalInv2V3`
- `Poincare4DModern.Core.swarmP1AF3_S31C_sub3V3_withOwnProbe_extraFull_uncond : Sub32Asm.Sub32AsmV3Sub3WithOwnProbe SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3`
- `Poincare4DModern.Core.swarmP1AF3_S31C_sub3V3_own_extraCore_uncond` (exact uncurried defeq match to `V0_03C.V0Sub3_Round2ExactCoreUpdateV3 SwarmP1AStage3ExtraCorePred V0CanonicalInv2V3`)
- `Poincare4DModern.Core.swarmP1AF3_S31C_sub3V3_own_extraFull_uncond` (exact uncurried defeq match to `V0_03C.V0Sub3_Round2ExactCoreUpdateV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3`)
- `Poincare4DModern.Core.S31CCanonicalInv2V4 : P1AStage4Round1InvPred`
- `Poincare4DModern.Core.swarmP1AF3_S31C_sub3V4_extraCore_uncond : V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraCorePred S31CCanonicalInv2V4`
- `Poincare4DModern.Core.swarmP1AF3_S31C_sub3V4_extraFull_uncond : V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraFullPred S31CCanonicalInv2V4`

### Direct End-to-End `V0_03B` Reductions → Frozen `Poincare4DModern.Core.hP1A_v3` (All of `F3-Sub3` Eliminated!)
- `Poincare4DModern.Core.swarmP1AF3_S31C_hP1A_v3_of_sub1Ext_sub2V4_extraCore`
- `Poincare4DModern.Core.swarmP1AF3_S31C_hP1A_v3_of_sub1Ext_sub2V4_extraFull`

---

## Verbatim `#print axioms` Output (`lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_03_CloseSub32AndF3Sub34D`, `exit 0`)

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_03_CloseSub32AndF3Sub34D.lean:393:0: 'Poincare4DModern.Core.swarmP1AF3_S31C_sub31_extraCore_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_03_CloseSub32AndF3Sub34D.lean:394:0: 'Poincare4DModern.Core.swarmP1AF3_S31C_sub31_extraFull_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_03_CloseSub32AndF3Sub34D.lean:395:0: 'Poincare4DModern.Core.swarmP1AF3_S31C_sub32V3_withOwnProbe_extraCore_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_03_CloseSub32AndF3Sub34D.lean:396:0: 'Poincare4DModern.Core.swarmP1AF3_S31C_sub32V3_withOwnProbe_extraFull_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_03_CloseSub32AndF3Sub34D.lean:397:0: 'Poincare4DModern.Core.swarmP1AF3_S31C_sub3V3_withOwnProbe_extraCore_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_03_CloseSub32AndF3Sub34D.lean:398:0: 'Poincare4DModern.Core.swarmP1AF3_S31C_sub3V3_withOwnProbe_extraFull_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_03_CloseSub32AndF3Sub34D.lean:399:0: 'Poincare4DModern.Core.swarmP1AF3_S31C_sub3V4_extraCore_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_03_CloseSub32AndF3Sub34D.lean:400:0: 'Poincare4DModern.Core.swarmP1AF3_S31C_sub3V4_extraFull_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_03_CloseSub32AndF3Sub34D.lean:401:0: 'Poincare4DModern.Core.swarmP1AF3_S31C_hP1A_v3_of_sub1Ext_sub2V4_extraCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_03_CloseSub32AndF3Sub34D.lean:402:0: 'Poincare4DModern.Core.swarmP1AF3_S31C_hP1A_v3_of_sub1Ext_sub2V4_extraFull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_03_CloseSub32AndF3Sub34D.lean:403:0: 'Poincare4DModern.Core.swarmP1AF3_S31C_sub32V3_own_extraCore_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_03_CloseSub32AndF3Sub34D.lean:404:0: 'Poincare4DModern.Core.swarmP1AF3_S31C_sub32V3_own_extraFull_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_03_CloseSub32AndF3Sub34D.lean:405:0: 'Poincare4DModern.Core.swarmP1AF3_S31C_sub3V3_own_extraCore_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_03_CloseSub32AndF3Sub34D.lean:406:0: 'Poincare4DModern.Core.swarmP1AF3_S31C_sub3V3_own_extraFull_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Build completed successfully (4198 jobs).
```

## Hygiene Audit
- **Forbidden token scan** (`sorry|admit|axiom|unsafe|partial|native_decide|implemented_by|extern`) across all `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_*.lean` files: **0 matches**.
- **Strict exclusive file prefix**: `git diff --name-only` is empty; only `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_*.lean` and `coord_lead/W2/P1A/CLI_F3_SUB31_ACCEL_DONE.md` were written.

---

## AUTO-CHAIN (MSG 19+20+23): Frontier #3 `Sub2.5` Piece 3 (`ChildB` — Meridian-Tubed Top Caps `CB`)

With `F3-Sub3` closed and wired into `Frontier_Swarm_V10`, `CLI_F3_SUB31_ACCEL` auto-chained into **`Sub2.5` `ChildB`** (`Extra05ESub25ChildBData` on concrete `s2bShellPinched` Stage-2 bodies, zero overlap with `CLI_F3_SUB2_5` `S2B_*` / `p1b-1a-sub4` `Sub32V2_05A*` / `CLI_F3_SUB25_05E` `05E_04C+`).

### Top-Down Assembly Theorem Compiled (`k = 2`, `exit 0`, 0 warnings, 0 `sorry`)
- **File**: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_04B0_Sub25ChildBAssembly4D.lean` (`.olean` built in `7.4s`)
- **Theorem**: `Poincare4DModern.Core.s31c_sub25_childB_of_pieces`
- **Remaining named pieces (`k = 2`)**:
  1. `P₁`: `Poincare4DModern.Core.S31CSub25DualSpherePiece` (Round-1 localized punctured dual sphere cap `D_sph : SmoothCap4D b_punc` from `sep.M_B1 k` on straightened retained base `F_str`, global `b_A ∪ b_B` / `exactNeckAndSlab` / Stage-1 / `Z_body` clearance, finite double points, and controlled `SwarmFilledPairing` against every `sep.M_B1 m`) — **IN PROGRESS (`S31C_04B1A` + `S31C_04B1B`)**.
  2. `P₂`: `Poincare4DModern.Core.S31CSub25MeridianTubePiece` (embedded 4D framed meridian tube from `bB` along the 4-leg Stage-1 torus corridor + seam + straightened base arc into `b_punc`, glued smoothly onto `D_sph` via `glueSmooth4DAlongSeam`) — **NEXT (`S31C_04B2A` + `S31C_04B2B`)**.
- **Verbatim `#print axioms`**:
  ```text
  info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_04B0_Sub25ChildBAssembly4D.lean:538:0: 'Poincare4DModern.Core.s31cMerTubeSeamAngle_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
  info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_04B0_Sub25ChildBAssembly4D.lean:539:0: 'Poincare4DModern.Core.s31cMerTubeSeamAlpha_rotAngle' depends on axioms: [propext, Classical.choice, Quot.sound]
  info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_04B0_Sub25ChildBAssembly4D.lean:540:0: 'Poincare4DModern.Core.s31cMerTubeSeamAlpha_dist_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
  info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_04B0_Sub25ChildBAssembly4D.lean:541:0: 'Poincare4DModern.Core.s31c_sub25_cball_props' depends on axioms: [propext, Classical.choice, Quot.sound]
  info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S31C_04B0_Sub25ChildBAssembly4D.lean:542:0: 'Poincare4DModern.Core.s31c_sub25_childB_of_pieces' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```


ATOMIC_CLOSED — Superseded by unconditional Slot 1 / ChildA / P1B / Sub3.1 closures (07:48 GMT+8).
