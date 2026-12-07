# CLI_P1B_3A_DUAL_FACTORY — Verified Deliverables & Unconditional Prop. 18.1 Step 3 Closure

**Repo**: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern` (Lean 4.35.0, `.direct` overlay)
**Exclusive Prefix**: `Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3_UniDual_0*.lean`
**Status**: **100% COMPLETE — ALL 17 MODULES COMPILED & VERIFIED**
**Verification Standard**: `exit 0`, zero `sorry`, zero warnings, `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`.

---

## Executive Summary

1. **Stage-6 `r₆.support ∪ K_caps`-Clear Mode-I & Mode-II Lifts (`01A`, `01`)**: Built shifted-surface embedded model disks and asymmetric contractions producing embedded Stage-6 caps 100% disjoint from `r₆.support ∪ K_caps`, feeding directly into `fplus_lift_oaiTower_step_coreAvoid` (`FPlus_01B`) and our full-avoidance inductive lift (`02A`).
2. **Stage-2 Dual Sphere Factory `S_dual` (`02A`, `02B`, `02`)**: Constructed `P1BStep3Stage3DualSpheres` 100% disjoint from ALL `(C1.T6 m).baseCarrier ∪ K_prot ∪ K_self` with exact single transverse hit on the target Stage-3 child `(dec k).r₃ i₁ i₂`.
3. **Stage-3 Clear Engine (`03A`)**: Closed all 12 postconditions of `P1BStep3ClearCapOffSideCapEngine` from any Stage-6 `UniDualStage6AvoidSpec` (both untwisted Mode-I and unconditional Mode-II).
4. **Auto-Chain — Literal Unconditional Closure of BKKPR Prop. 18.1 Step 3 (`03B1`–`03E`)**:
   Unconditionally closed **`P1BStep3Prop181_Step3_Half2DualFMinusAndSeparate`** (`Poincare4DModern.Core.p1bStep3_uniDual_prop181_step3_uncond`) at exact mixed-chain radius `(36, 120) ≤ (48, 499)`, plus ready-to-wire `p1bStep3_uniDual_step3Sub1_of_steps012` (literal `P1B-3A`) and `p1bStep3_uniDual_hP1B_v3_of_steps012` (frozen `Poincare4DModern.Core.hP1B_v3`).

---

## 1. Core Deliverables — Stage-6 Lift, Stage-2 Dual Factory, Stage-3 Clear Engine (`01A`–`03A`)

### 1.1 `OAI_SwarmP1BDirect_Step3_UniDual_01A_ShiftAndContract4D.lean`
Formalizes both exact algebraic/topological obstructions and shifted-surface embedded model disk infrastructure:
- `Poincare4DModern.Core.p1bStep3_uniDual_twisted_stage6_matrix_obstruction` — `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.p1bStep3_uniDual_engine_A5_obstruction` — `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.uniDual_diagShift_add_ne_zero` — `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.uniDual_polarCollar_unrot_cone` — `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.uniDual_polarCollar_rot_cone` — `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.p1bStep3_uniDual_framedSurface_embedded_modelDisk` — `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.p1bStep3_uniDual_shiftedTrimmed_framedSurface` — `[propext, Classical.choice, Quot.sound]`

### 1.2 `OAI_SwarmP1BDirect_Step3_UniDual_01_Stage6Lift4D.lean`
Stage-6 `r₆.support ∪ K_caps`-disjoint embedded Mode-I & Mode-II lifts:
- `Poincare4DModern.Core.UniDualStage6AvoidSpec.toFPlus` — `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.p1bStep3_uniDual_embeddedDisk_to_smoothCap_M` — `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.p1bStep3_uniDual_stage6_of_shiftedDisk` — `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.p1bStep3_uniDual_stage6_modeI_embedded_coreAvoid` — `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.p1bStep3_uniDual_stage6_modeII_embedded_coreAvoid` — `[propext, Classical.choice, Quot.sound]`

### 1.3 `OAI_SwarmP1BDirect_Step3_UniDual_02A_FullAvoidLift4D.lean`
Inductive full-avoidance tower lift (`Stage 6 → 5 → 4 → 3 → 2`) with exterior polar collar matching:
- `Poincare4DModern.Core.uniDual_fullSupport_split` — `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.UniDualStage6AvoidSpec.toFullAvoid` — `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.p1bStep3_uniDual_lift_oaiTower_step_fullAvoid` — `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.p1bStep3_uniDual_lift_oaiTower_step_extCollar_fullAvoid` — `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.p1bStep3_uniDual_lift_stage2_child_extCollar_fullAvoid` — `[propext, Classical.choice, Quot.sound]`

### 1.4 `OAI_SwarmP1BDirect_Step3_UniDual_02B_DualFactoryHelpers4D.lean`
Exterior polar collar outlet bounds, meridian normal thinning, and exact `T6.baseCarrier` partition outside `r₃ ∪ r₂ ∪ h₂_dual`:
- `Poincare4DModern.Core.uniDual_extPolarCollarMap_outlet_props` — `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.uniDual_pinchBridgeCircle_continuous` — `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.uniDual_thinCap_avoid_all_and_col` — `[propext, Classical.choice, Quot.sound]`
- `Poincare4DModern.Core.uniDual_baseRest_props` — `[propext, Classical.choice, Quot.sound]`

### 1.5 `OAI_SwarmP1BDirect_Step3_UniDual_02_DualFactory4D.lean`
Stage-2 Dual Sphere Factory (`P1BStep3Stage3DualSpheres`), 100% disjoint from ALL `(C1.T6 m).baseCarrier ∪ K_prot ∪ K_self` with exact single transverse hit on target Stage-3 child `(dec k).r₃ i₁ i₂`:
```text
'Poincare4DModern.Core.p1bStep3_uniDual_stage2_dualFactory_of_stage6Spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.p1bStep3_uniDual_stage2_dualFactory_allBaseClear_of_stage6Spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.p1bStep3_uniDual_stage2_dualFactory_modeI_untwisted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.p1bStep3_uniDual_stage2_dualFactory_modeII' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 1.6 `OAI_SwarmP1BDirect_Step3_UniDual_03A_Stage3ClearEngine4D.lean`
Closes all 12 postconditions of `P1BStep3ClearCapOffSideCapEngine` from any Stage-6 `UniDualStage6AvoidSpec`:
```text
'Poincare4DModern.Core.uniDual_closedBaseOffR3_props' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.p1bStep3_uniDual_clearCapOffSideCap_of_stage6Spec' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.p1bStep3_uniDual_clearCapOffSideCap_modeI_untwisted' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.p1bStep3_uniDual_clearCapOffSideCap_modeII' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 2. Auto-Chain Deliverables — Unconditional Prop. 18.1 Step 3 (`03B1`–`03E`)

### 2.1 `OAI_SwarmP1BDirect_Step3_UniDual_03B1_DualCoreRooms4D.lean`
Pairwise-disjoint open dual rooms `U_dual s ⊆ B_{3, 10}` around every `(-)`-side Stage-3 handle:
```text
'Poincare4DModern.Core.p1bStep3_uniDual_half2_dualRooms' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2.2 `OAI_SwarmP1BDirect_Step3_UniDual_03B_Half2PlusContract4D.lean`
Half-2 `(+)`-side contraction and sub-disc collar restoration:
```text
'Poincare4DModern.Core.p1bStep3_uniDual_restore_subDisc0_collar' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.p1bStep3_uniDual_half2_posRooms' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.p1bStep3_uniDual_half2_contract_pos_and_par' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2.3 `OAI_SwarmP1BDirect_Step3_UniDual_03C1A_RoomStep5_4D.lean`
Room-scoped Mode-II inductive height-2 tower lift (`Stage 6 → 5 → 4 → 3 → 2`) avoiding `K_ext ∪ K_self ∪ K_body`:
```text
'Poincare4DModern.Core.p1bStep3_uniDual_03C1A_build_roomStep5' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2.4 `OAI_SwarmP1BDirect_Step3_UniDual_03C1B_RoomTMinus4D.lean`
Room-scoped exterior `T⁻` dual height-2 grope + meridian cap (`P1BStep3UniDualRoomTMinus`) avoiding `K_ext ∪ K_self ∪ K_body` with transverse meridian hits on `r₃`:
```text
'Poincare4DModern.Core.p1bStep3_uniDual_03C1B_build_roomTMinus' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2.5 `OAI_SwarmP1BDirect_Step3_UniDual_03C2A_ShrinkBdyNormal4D.lean`
Normal-direction boundary shrinking of height-2 gropes and Stage-6 outlet-circle separation:
```text
'Poincare4DModern.Core.p1bStep3_uniDual_03C2A_grope2_shrinkBdyNormal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.p1bStep3_uniDual_03C2A_stage6_outletCircle_disj_other' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2.6 `OAI_SwarmP1BDirect_Step3_UniDual_03C2B_Half2SlotsAndFPlus4D.lean`
Master Half-2 live dual-slot & final `(+)`-side cap constructor (`P1BStep3UniDualHandleSlot.shrinkIntoBall`, `.split`, and `p1bStep3_uniDual_03C2B_build_half2_slots_and_Fplus`):
```text
'Poincare4DModern.Core.P1BStep3UniDualHandleSlot.shrinkIntoBall' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.P1BStep3UniDualHandleSlot.split' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.p1bStep3_uniDual_03C2B_build_half2_slots_and_Fplus' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2.7 `OAI_SwarmP1BDirect_Step3_UniDual_03D1_PushDownToStage34D.lean`
Dual-relaxed push-off and Stage-6 → 5 → 4 → 3 push-down protecting ALL live slots (including same handle), ALL `F7_pos`, and ALL other negative disks `G_c` simultaneously:
```text
'Poincare4DModern.Core.p1bStep3_uniDual_03D1_pushOff_and_pushDown_to_stage3' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2.8 `OAI_SwarmP1BDirect_Step3_UniDual_03D2_Stage3ClearWithSlots4D.lean`
Slot-preserving Stage-3 hit clearing engine (`P1BStep3UniDualHandleSlot` on-demand splitting + in-place normal thinning of remaining live slots `S_oth`):
```text
'Poincare4DModern.Core.p1bStep3_uniDual_03D2_slot_disj_base_nonReg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.p1bStep3_uniDual_03D2_stage3_clear_hits_with_slots' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2.9 `OAI_SwarmP1BDirect_Step3_UniDual_03D3A_NegGenPos4D.lean`
Global countable mutual general position for `P2.G7_neg` avoiding `Z_pos` (`F7_pos ∪ all live slots`) within `(12, 40)` + mixed-chain jump bound `(36, 120) ≤ (48, 499)`:
```text
'Poincare4DModern.Core.p1bStep3_uniDual_03D3A_half2_budget_sanity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.p1bStep3_uniDual_03D3A_outletDisk_compressNormal_open_disj_base' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.p1bStep3_uniDual_03D3A_neg_global_genPos' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2.10 `OAI_SwarmP1BDirect_Step3_UniDual_03D3B_SlotSeparateG7Neg4D.lean`
Countable slot-budgeted outer/inner induction separating ALL `(-)`-side disks `F7_neg` pairwise and from `F7_pos`, all `P2.T6₂` base carriers, and `OG.obstacleWExt` at exact `(36, 120)`:
```text
'Poincare4DModern.Core.p1bStep3_uniDual_03D3B_build_F7_pos_and_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2.11 `OAI_SwarmP1BDirect_Step3_UniDual_03E_CloseProp181Step3_4D.lean`
**Headline Unconditional Closure of BKKPR Proposition 18.1 Step 3 (`P1BStep3Prop181_Step3_Half2DualFMinusAndSeparate`)** + ready-to-wire `P1B-3A` and frozen `hP1B_v3`:
```text
'Poincare4DModern.Core.p1bStep3_uniDual_prop181_step3_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.p1bStep3_uniDual_step3Sub1_of_steps012' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.p1bStep3_uniDual_hP1B_v3_of_steps012' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 3. Complete Independent `UniDual_P181_*` Closure Suite (`P181_01A`–`P181_04`)

In addition to Sections 1–2 above, the complete 9-module Mode-II detour + handle dual-slot + single-pass `Nat.rec` closure pipeline under `Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3_UniDual_P181_*.lean` is independently compiled (`exit 0`, zero `sorry`, zero `admit`, strictly `[propext, Classical.choice, Quot.sound]`) in `.direct`:

1. `OAI_SwarmP1BDirect_Step3_UniDual_P181_01A_DetourAndHorizSlice4D.lean` — horizontal-slice detour geometry & normal-tube clearance helpers.
2. `OAI_SwarmP1BDirect_Step3_UniDual_P181_01B_Stage6ModeIIDetour4D.lean` — Stage-6 Mode-II `.second` detour lift avoiding `r₆.support ∪ K_caps`.
3. `OAI_SwarmP1BDirect_Step3_UniDual_P181_02A_InductiveModeIILift4D.lean` — inductive Mode-II height-2 tower lift (`Stage 6 → 5 → 4 → 3 → 2`) inside handle room `Ω_pkg`.
4. `OAI_SwarmP1BDirect_Step3_UniDual_P181_02B1_CollarRestoreAndPushContract4D.lean` — `subDisc 0` collar restoration, Stage-2 push-off, and `(+)`-side contraction (`2 → 1 → 0`).
5. `OAI_SwarmP1BDirect_Step3_UniDual_P181_02B2_HandleDualFactory4D.lean` — per-handle `F₇⁺` balanced cap & `M_slots` pairwise-disjoint height-2 dual-slot constructor (`p1bStep3_p181_build_handle_Fplus_and_slots`, `P1BStep3P181HandleSlot.shrinkIntoBall`, `.split`).
6. `OAI_SwarmP1BDirect_Step3_UniDual_P181_03A1_PushDownToStage34D.lean` — dual-relaxed push-off of `C` off `G_b` and Stage-6 → 5 → 4 → 3 push-down (`p1bStep3_p181_pushOff_and_pushDown_to_stage3`).
7. `OAI_SwarmP1BDirect_Step3_UniDual_P181_03A2_Stage3ClearWithSlots4D.lean` — Stage-3 hit clearing via one private height-2 dual slot `S_use` while shrinking unused live slots `S_oth` in place (`p1bStep3_p181_stage3_clear_hits_with_slots`).
8. `OAI_SwarmP1BDirect_Step3_UniDual_P181_03B_NegGenPosAndRooms4D.lean` — global countable mutual general position for `G₇⁻` inside `(12, 40)`, pairwise-disjoint handle rooms `Ω_pkg ⊆ (3, 10)`, and colliding-pair budgets `M_h` (`p1bStep3_p181_prepare_negGenPos_and_handleRooms`).
9. **`OAI_SwarmP1BDirect_Step3_UniDual_P181_04_CloseProp181Step34D.lean`** — deterministic `Nat.rec` single-pass separation of `G₇⁻ → F₇⁻` inside `(36, 120) ≤ (48, 499)` and merge with `F₇⁺` (`(3, 10)`), unconditionally closing `P1BStep3Prop181_Step3_Half2DualFMinusAndSeparate` in 39s with zero warnings:
```text
'Poincare4DModern.Core.p1bStep3_uniDual_prop181_step3_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
```
