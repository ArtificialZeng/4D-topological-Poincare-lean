# CLI_P1B_3A_SUB1C — Compiled Closure Log (Prop. 18.1 Auto-Chain)

All modules below were compiled via `zsh coord_lead/W2/P1B/build-direct.sh` with `exit 0`, zero `sorry`/`admit`/`axiom`/`unsafe`/`partial`/`native_decide`/`implemented_by`/`extern`, zero warnings, and verified `#print axioms` containing ONLY `[propext, Classical.choice, Quot.sound]`.

## Unconditional Closure: BKKPR Prop. 18.1 Step 0 (`P1BStep3Prop181_Step0_PrecontractDuals`)

- **Theorem**: `Poincare4DModern.Core.fplus_prop181_step0_precontractDuals_uncond : P1BStep3Prop181_Step0_PrecontractDuals`
- **File**: `Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3_FPlus_05B_CloseProp181Step04D.lean`
- **Compiled `.olean`**: `Poincare4DModern/Accept/.direct/Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3_FPlus_05B_CloseProp181Step04D.olean`
- **`#print axioms` output**:
  ```
  'Poincare4DModern.Core.fplus_prop181_step0_precontractDuals_uncond' depends on axioms: [propext,
   Classical.choice,
   Quot.sound]
  ```

## Supporting Compiled Modules (`Step3_FPlus_*`)

1. `Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3_FPlus_01A_CoreAvoidLift4D.lean`
   - `Poincare4DModern.Core.fplus_oaiStage_subStage_avoid` — `[propext, Classical.choice, Quot.sound]`
   - `Poincare4DModern.Core.fplus_lift_oaiStage6_inner_coreAvoid` — `[propext, Classical.choice, Quot.sound]`
2. `Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3_FPlus_01B_CoreAvoidStep4D.lean`
   - `Poincare4DModern.Core.fplus_lift_oaiTower_step_coreAvoid` — `[propext, Classical.choice, Quot.sound]`
   - `Poincare4DModern.Core.fplus_lift_stage3_child_coreAvoid` — `[propext, Classical.choice, Quot.sound]`
   - `Poincare4DModern.Core.fplus_lift_stage2_child_coreAvoid` — `[propext, Classical.choice, Quot.sound]`
3. `Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3_FPlus_02_Sub1BCReduction4D.lean`
   - `Poincare4DModern.Core.fplus_shrink_C1_collar` — `[propext, Classical.choice, Quot.sound]`
   - `Poincare4DModern.Core.fplus_step3_of_sub1BC_D_E` — `[propext, Classical.choice, Quot.sound]`
4. `Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3_FPlus_03A_ZeroImCollarUpgrade4D.lean`
   - Zero-Im exterior collar upgrade (`p1bStep3A_extPolarCollarMap`) — `[propext, Classical.choice, Quot.sound]`
5. `Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3_FPlus_04A_ModeIIStage6CoreAvoid4D.lean`
   - `Poincare4DModern.Core.fplus_stage6_realNormal_nbhd_full` — `[propext, Classical.choice, Quot.sound]`
   - `Poincare4DModern.Core.fplus_glue_detourCap_4band` — `[propext, Classical.choice, Quot.sound]`
   - `Poincare4DModern.Core.fplus_noSites_stage6_coreAvoid` — `[propext, Classical.choice, Quot.sound]`
   - `Poincare4DModern.Core.fplus_lift_oaiStage6_outer_coreAvoid` — `[propext, Classical.choice, Quot.sound]`
6. `Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3_FPlus_04B_ModeIITowerLifts4D.lean`
   - Mode-II core-avoiding tower lifts & `fplus_Kproj_disj_towerSupport` — `[propext, Classical.choice, Quot.sound]`
7. `Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3_FPlus_05A_Height4ContractAndBaseRest4D.lean`
   - `Poincare4DModern.Core.fplus_height4_grope_balanced_contract` — `[propext, Classical.choice, Quot.sound]`
   - `Poincare4DModern.Core.fplus_stage_polarBoundary` — `[propext, Classical.choice, Quot.sound]`
   - `Poincare4DModern.Core.fplus_stage1_baseRest_props` — `[propext, Classical.choice, Quot.sound]`
   - `Poincare4DModern.Core.fplus_Kproj_disj_of_openNbhd_circle` — `[propext, Classical.choice, Quot.sound]`
8. `Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3_FPlus_06A1_CoreSurfaceCover4D.lean` (Prop. 18.1 Step 1 Phase 1 helper)
   - `Poincare4DModern.Core.fplus_coreSurface_diff_bdry_sub_intSet` — `[propext, Classical.choice, Quot.sound]`
   - `Poincare4DModern.Core.fplus_extCollarStage_covers_oaiImage` — `[propext, Classical.choice, Quot.sound]`
   - `Poincare4DModern.Core.fplus_outlet_innerBand_mem_thinTorus` — `[propext, Classical.choice, Quot.sound]`
   - `Poincare4DModern.Core.fplus_outlet_innerBand_disj_otherSide_thinCollar` — `[propext, Classical.choice, Quot.sound]`
   - `Poincare4DModern.Core.fplus_extendBalancedCap_to_thinNormal` — `[propext, Classical.choice, Quot.sound]`
9. `Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3_FPlus_06A2a_MinusStage4Height2Lift4D.lean` (Prop. 18.1 Step 1 Phase 1 height-2 Stage-4/5/6 lift)
   - `Poincare4DModern.Core.fplus_stage4_height2_lift_with_coreCover` — `[propext, Classical.choice, Quot.sound]`
10. `Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3_FPlus_06A2b_MinusStage4ExactCaps4D.lean` (Prop. 18.1 Step 1 Phase 1 exact-collar balanced Stage-5 caps)
    - `Poincare4DModern.Core.fplus_stage4_build_exactCaps` — `[propext, Classical.choice, Quot.sound]`
11. `Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3_FPlus_06C1_UnembedAndPatchNecks4D.lean` (Prop. 18.1 Step 1 Piece 2 unembedding with outer-annulus identity, inner-disc restriction, and planar-patch matched necks + target gropes)
    - `Poincare4DModern.Core.fplus_countable_unembed_caps_with_outerAnnulus` — `[propext, Classical.choice, Quot.sound]`
    - `Poincare4DModern.Core.fplus_smoothCap_restrict_inner_disc` — `[propext, Classical.choice, Quot.sound]`
    - `Poincare4DModern.Core.fplus_singlePatch_build_necks_and_target_gropes` — `[propext, Classical.choice, Quot.sound]`
12. `Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3_FPlus_06C2_PushEmbeddedCapsToR3Patch4D.lean` (Prop. 18.1 Step 1 Piece 2 embedded-cap general position, multi-cap tower push-down onto `r₃`, multi-cap planar-patch sliding, and normal-far thinning)
    - `Poincare4DModern.Core.fplus_embeddedCap_genPos_with_tower` — `[propext, Classical.choice, Quot.sound]`
    - `Poincare4DModern.Core.fplus_singleHandle_pushDown_embedded_caps_to_r3` — `[propext, Classical.choice, Quot.sound]`
    - `Poincare4DModern.Core.fplus_singleHandle_slide_embedded_caps_into_patch` — `[propext, Classical.choice, Quot.sound]`
    - `Poincare4DModern.Core.fplus_subCap_far_disj_closed` — `[propext, Classical.choice, Quot.sound]`

## Next In Progress (Auto-Chain)
- Prop. 18.1 Step 1 (`P1BStep3Prop181_Step1_Half1Height2AndR6Minus`) Piece 2 (`FPlus_06C3`) and unconditional Step 1 + full Pillar B (`hP1B_v3`) closure (note: Steps 0, 2, 3 are all now compiled on disk!).
