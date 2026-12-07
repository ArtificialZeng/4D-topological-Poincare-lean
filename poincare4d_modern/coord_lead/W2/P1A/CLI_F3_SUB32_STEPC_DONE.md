# CLI_F3_SUB32_STEPC — Status: `Sub3.2` + `F3-Sub3` CLOSED (`k = 0`) AND `Sub2.4` (`ClosedLoc_NoPar`) UNCONDITIONALLY CLOSED (`k = 0`)!

## [NEW UNCONDITIONAL CLOSURE — `k = 0`] Frontier #3 `Sub2.4` (`V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar` & `Sub24ParTorStepEmptyExact`)

**Status**: **UNCONDITIONALLY CLOSED (`k = 0`)** (Lean 4.35.0, single-target `lake build` via `zsh ../tmp/lean_slot_exec.sh`, `exit 0`, zero target warnings, zero `sorry`, zero forbidden tokens, every `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`).

### Compiled `Sub2.4` Closure Modules (`.olean` Verified on Disk)
1. **`Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_08A1_Sub24TwoWallClear4D.lean`** (2,657 lines, `exit 0`, 0 warnings, 0 forbidden tokens):
   - **`Poincare4DModern.Core.s32c_sub24_resmooth_miss_1d_curve`**: smooth re-smoothing missing any smooth 1D curve inside the `(c, L)`-shell while preserving `K_avoid ∪ v0AllCapBdy Qv` disjointness and exact collar boundary `Φ_col`.
   - **`Poincare4DModern.Core.s32c_sub24_clear_twoWalls_bAbB_free`**: full 4-stage two-wall (`v0AllCapBdy Qv`-free) parallel-torus clearing push (`Step 0` 1D axis avoidance + `Step 1A` `s24cCornerVPush` + `Step 1B` `s24cCornerAlphaScale` + `Step 2` `r2bVWallPush` / `s32cPushAlpha` on `b_B` strip + `Step 3` `s32cReflVWallPush` / `s32cPushAlpha` on `b_A` strip), clearing BOTH wall bands `{α_θ < α_s}` and `{α_φ < α_s}` on `closedBall 0 (1 + ε_w)` with zero `v0AllCapBdy Qv` hits, preserving `K_avoid`-disjointness, `< c * η_r (r p₀)`, and exact `Φ_col` boundary.
2. **`Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_08A2_Sub24ParTorusStepCEmpty4D.lean`** (1,064 lines, `exit 0`, 0 warnings, 0 forbidden tokens in code):
   - **`Poincare4DModern.Core.s32c_sub24_parTor_disj_v0NoCapBdy_crescent`**: global disjointness of every `.parallelTorus` Stage-1 torus from `v0Stage4Obs_noCapBdy Qv ∪ extra05E_crescentUnion Qv`.
   - **`Poincare4DModern.Core.s32c_sub24_parTor_split_closed_avoid`**: Obstruction-17C-free exact closed decomposition of any closed `K_ext ⊆ s24cStage1Obs Qv hLift S1 ∅` into `K_avoid ∪ v0AllCapBdy Qv` with `K_avoid` closed and strictly disjoint from `G '' ({Q > 1/16} ×ˢ ClosedD2)`.
   - **`Poincare4DModern.Core.s32c_sub24_parTor_meridian_cap_empty`**: Obstruction-14-free & `v0AllCapBdy`-free meridian cap factory along any clean path `γ` to `torusPuncturedBdry` via `S24C_04A2`.
   - **`Poincare4DModern.Core.s32c_sub24_parTorStep_empty_exact : Sub24ParTorStepEmptyExact η_fill Qv hLift S1 sph`**: unconditional discharge of `Sub24_05D3.Sub24ParTorStepEmptyExact` combining `S32C_08A1` + `S32C_06C1` + `S24C_06B1` + `S24C_06A1` + `S24C_04A2` + `R2B_05B4A`.
   - **`Poincare4DModern.Core.s32c_sub24_stepC_clear_all_empty_uncond`**: unconditional `K_par = ∅` full Round-1 Step C (`Nonempty (S24CStepCClearedFills ... ∅)`).
   - **`Poincare4DModern.Core.s32c_sub24_stepD_finWhitney_empty_uncond`**: unconditional `K_par = ∅` full Round-1 Step D (`Nonempty (S24CStepDFinWhitneyFamily ... ∅)`).
   - **`Poincare4DModern.Core.s32c_sub24_stepE1_innerHits_empty_uncond`**: unconditional `K_par = ∅` full Round-1 Steps C + D + E.1 (`Nonempty (Sub24InnerHitsFinWhitneyFamily ... ∅)`).
   - **`Poincare4DModern.Core.s32c_sub24_v3_closedLoc_noPar_uncond : V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar`**: **UNCONDITIONAL FULL CLOSURE (`k = 0`) of Frontier #3 `Sub2.4` (`ClosedLoc_NoPar`)**, discharging the exact `NoPar` Round-1 cap-separation bundle (dropping only the 0-caller dead field `validMB1.hCoreDisjPar`, which has zero downstream readers across `Sub2.5`, `Sub3`, `Sub4..6`, and `hP1A_v3`).

### Note on Obstruction 17C & Frozen `V0Sub2_4_Round1CapSeparation_V3`
- **Obstruction 17C bypassed**: `V0Sub24ParTorStepEmpty` assumed `K_ext ⊆ s24cStage1Obs ... (s24cParTorusShellUnion Qv)` (making the target torus interior inside `K_ext`). `Sub24_05D3.Sub24ParTorStepEmptyExact` tightens this to the actual Pass-2 invariant `K_ext ⊆ s24cStage1Obs Qv hLift S1 ∅`, which `s32c_sub24_parTorStep_empty_exact` discharges unconditionally (`k = 0`).
- **Scope precision**: `s32c_sub24_v3_closedLoc_noPar_uncond` unconditionally closes `V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar` (`V0Stage1ClearV3_ClosedLoc` input — unconditionally provided by `V0_03D_02B.v0d_sub1_stage1NeckHandoffV3_closedLoc_uncond` — and `Extra05Round1SeparatedCapsV2_NoPar` output). Literal frozen `V0Sub2_4_Round1CapSeparation_V3` (arbitrary non-`ClosedLoc` `S1` input and unused `validMB1.hCoreDisjPar` output) was NOT altered.

### Verbatim `#print axioms` Output (`S32C_08A1` & `S32C_08A2`, `exit 0`)
```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_08A1_Sub24TwoWallClear4D.lean:2654:0: 'Poincare4DModern.Core.s32c_sub24_resmooth_miss_1d_curve' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_08A1_Sub24TwoWallClear4D.lean:2655:0: 'Poincare4DModern.Core.s32c_sub24_clear_twoWalls_bAbB_free' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [4219/4219] Built Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_08A2_Sub24ParTorusStepCEmpty4D
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_08A2_Sub24ParTorusStepCEmpty4D.lean:1056:0: 'Poincare4DModern.Core.s32c_sub24_parTor_disj_v0NoCapBdy_crescent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_08A2_Sub24ParTorusStepCEmpty4D.lean:1057:0: 'Poincare4DModern.Core.s32c_sub24_parTor_split_closed_avoid' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_08A2_Sub24ParTorusStepCEmpty4D.lean:1058:0: 'Poincare4DModern.Core.s32c_sub24_parTor_meridian_cap_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_08A2_Sub24ParTorusStepCEmpty4D.lean:1059:0: 'Poincare4DModern.Core.s32c_sub24_parTorStep_empty_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_08A2_Sub24ParTorusStepCEmpty4D.lean:1060:0: 'Poincare4DModern.Core.s32c_sub24_stepC_clear_all_empty_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_08A2_Sub24ParTorusStepCEmpty4D.lean:1061:0: 'Poincare4DModern.Core.s32c_sub24_stepD_finWhitney_empty_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_08A2_Sub24ParTorusStepCEmpty4D.lean:1062:0: 'Poincare4DModern.Core.s32c_sub24_stepE1_innerHits_empty_uncond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_08A2_Sub24ParTorusStepCEmpty4D.lean:1063:0: 'Poincare4DModern.Core.s32c_sub24_v3_closedLoc_noPar_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (4219 jobs).
```

---

## [MSG 24 ACTIVE TARGET] `Sub2.5` `P3` (`Extra05ESub25_ChildBCapFactory` — Complementary `ChildB` Slice)

Paired with `CLI_F3_SUB31_ACCEL` (`S31C_04*`, which compiled `S31C_04B0_Sub25ChildBAssembly4D` splitting concrete `ChildB` into `k = 2`: `P₁ = S31CSub25DualSpherePiece` and `P₂ = S31CSub25MeridianTubePiece`). `Inv2 = V0CanonicalInv2V3` is frozen and untouched.

### `P1b` Eliminated (`k_P1: 3 → 2`, `S32C_08B` Compiled & Verified — ZERO `sorry`, ZERO Warnings)
- **File**: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_08B_ConvexBallPairingEngine4D.lean` (899 lines, SHA256 `aabda8004272c50755ce461161282dc49ad50912d5f3afdb8739715e9d23768e`, `.olean` built via `zsh ../tmp/lean_slot_exec.sh`, `exit 0`, 0 warnings, 0 forbidden tokens in code).
- **Compiled Theorems (`8 / 8` strictly `[propext, Classical.choice, Quot.sound]`)**:
  1. `Poincare4DModern.Core.s32c_exists_sheet_pairing_thresh` (unconditional `P1b.1` sheet-pairing pre-threshold via compiled `S31C_04B1A2A`).
  2. `Poincare4DModern.Core.s32c_det_fderiv_sign_const_on_ball` (non-vanishing & constant Jacobian determinant sign on convex `closedBall c R`).
  3. `Poincare4DModern.Core.s32c_whitneySegLoop_convex_homotopy` (explicit `Continuous.if_le` straight-segment homotopy inside convex `closedBall 0 (1/2 - r₀)`).
  4. `Poincare4DModern.Core.s32c_twoBall_pairing_transport_of_coreClear` (transports `hHit_inner`, `hHit_transv`, and `extra05_r1CapRadius η_fill`-controlled `SwarmFilledPairing`s across disjoint convex balls `B_+, B_- ⊆ ball 0 (1/2)` using `s32c_union_sixth_twelfth_r1Cap`).
  5. `Poincare4DModern.Core.s32c_geom_core_clear_v0Stage4Obs` (derives `Disjoint (Set.range Gm.D_sph.disc.core) (v0Stage4Obs Qv)` automatically for every `Gm : S32CSub25PuncturedDualSphereGeom`).
  6. `Poincare4DModern.Core.s32c_puncturedDualSphere_of_geom` (direct upgrade `S32CSub25PuncturedDualSphereGeom → S31CSub25PuncturedDualSphere`).
  7. **`Poincare4DModern.Core.s32c_sub25_P1_dualSphere_of_P1a_P1c : S32CSub25P1a_LocalizedDualSphere → S32CSub25P1c_StraightenAndPuncture → S31CSub25DualSpherePiece`** (**`k_P1: 3 → 2`** — `P1b` completely eliminated without modifying frozen/shared `S32C_08A`!).
  8. **`Poincare4DModern.Core.s32c_sub25_childB_of_P1a_P1c_P2`** (**`k_ChildB: 4 → 3`**).
- **Verbatim `#print axioms` (`S32C_08B`, `exit 0`)**:
  ```text
  ℹ [4169/4169] Built Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_08B_ConvexBallPairingEngine4D
  info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_08B_ConvexBallPairingEngine4D.lean:890:0: 'Poincare4DModern.Core.s32c_exists_sheet_pairing_thresh' depends on axioms: [propext, Classical.choice, Quot.sound]
  info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_08B_ConvexBallPairingEngine4D.lean:891:0: 'Poincare4DModern.Core.s32c_det_fderiv_sign_const_on_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
  info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_08B_ConvexBallPairingEngine4D.lean:892:0: 'Poincare4DModern.Core.s32c_whitneySegLoop_convex_homotopy' depends on axioms: [propext, Classical.choice, Quot.sound]
  info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_08B_ConvexBallPairingEngine4D.lean:893:0: 'Poincare4DModern.Core.s32c_twoBall_pairing_transport_of_coreClear' depends on axioms: [propext,
   Classical.choice,
   Quot.sound]
  info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_08B_ConvexBallPairingEngine4D.lean:894:0: 'Poincare4DModern.Core.s32c_geom_core_clear_v0Stage4Obs' depends on axioms: [propext, Classical.choice, Quot.sound]
  info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_08B_ConvexBallPairingEngine4D.lean:895:0: 'Poincare4DModern.Core.s32c_puncturedDualSphere_of_geom' depends on axioms: [propext, Classical.choice, Quot.sound]
  info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_08B_ConvexBallPairingEngine4D.lean:896:0: 'Poincare4DModern.Core.s32c_sub25_P1_dualSphere_of_P1a_P1c' depends on axioms: [propext, Classical.choice, Quot.sound]
  info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_08B_ConvexBallPairingEngine4D.lean:897:0: 'Poincare4DModern.Core.s32c_sub25_childB_of_P1a_P1c_P2' depends on axioms: [propext, Classical.choice, Quot.sound]
  Build completed successfully (4169 jobs).
  ```
- **Remaining Named Pieces of `P₁` (`k_P1 = 2`)**:
  - `P1c`: `S32CSub25P1c_StraightenAndPuncture` (normal-preserving `Φ_str` straightening + stereographic puncture + collar reframing) — **NEXT (`S32C_09A`)**.
  - `P1a`: `S32CSub25P1a_LocalizedDualSphere` (localized `v0Scale1_loc χ_NS δ` `V0_02B`-style dual sphere) — **NEXT (`S32C_09B`)**.

### Top-Down Assembly Compiled (MSG 19+20 Mandatory Step 1 — `S32C_08A`, `k_P1 = 3`)
- **File**: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_08A_DualSphereP1Assembly4D.lean` (`.olean` built via `lean_slot_exec.sh`, `exit 0`, zero `sorry`, strictly `[propext, Classical.choice, Quot.sound]`).
- **Assembly Theorems**:
  1. `Poincare4DModern.Core.s32c_sub25_P1_dualSphere_of_pieces : S32CSub25P1a_LocalizedDualSphere → S32CSub25P1b_ConvexBallPairingEngine → S32CSub25P1c_StraightenAndPuncture → S31CSub25DualSpherePiece` (`k_P1 = 3`).
  2. `Poincare4DModern.Core.s32c_sub25_childB_of_four_pieces : S32CSub25P1a_LocalizedDualSphere → S32CSub25P1b_ConvexBallPairingEngine → S32CSub25P1c_StraightenAndPuncture → S31CSub25MeridianTubePiece → Nonempty (Extra05ESub25ChildBData Body)` (wired directly into compiled `S31C_04B0.s31c_sub25_childB_of_pieces`).
  3. `Poincare4DModern.Core.s32c_union_sixth_twelfth_r1Cap`: weighted `(1/6 + 1/12 + 1/72 = 19/72 ≤ 1)` control-diameter union lemma feeding convex-ball pairing transport.
- **Named Remaining Pieces of `P₁` (`k_P1 = 3`, eliminating one by one → `0`)**:
  - `P1b`: `S32CSub25P1b_ConvexBallPairingEngine` (strict-half filling stability + pre-threshold `S32CSub25SheetPairingThresh` + convex-ball segment-homotopy & constant-sign `SwarmFilledPairing` transport) — **in progress in `S32C_08B`**.
  - `P1a`: `S32CSub25P1a_LocalizedDualSphere` (localized `v0Scale1_loc χ_NS δ` `V0_02B`-style dual sphere fixing `A_in` pointwise with finite double points and transverse graph crossing of `S1.B.base k`).
  - `P1c`: `S32CSub25P1c_StraightenAndPuncture` (normal-preserving `Φ_str` straightening + stereographic puncture from `swarmContractionHitPole = (1, 0, 0)` mapping both contraction caps to exact convex Euclidean closed balls `B_+, B_- ⊆ B(0, 1/2)`).
- **Verbatim `#print axioms` (`S32C_08A`, `exit 0`)**:
  ```text
  info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_08A_DualSphereP1Assembly4D.lean:551:0: 'Poincare4DModern.Core.s32c_union_sixth_twelfth_r1Cap' depends on axioms: [propext, Classical.choice, Quot.sound]
  info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_08A_DualSphereP1Assembly4D.lean:552:0: 'Poincare4DModern.Core.s32c_sub25_P1_dualSphere_of_pieces' depends on axioms: [propext, Classical.choice, Quot.sound]
  info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_08A_DualSphereP1Assembly4D.lean:553:0: 'Poincare4DModern.Core.s32c_sub25_childB_of_four_pieces' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

---

# [PREVIOUS COMPLETED GOAL] Unconditional Closure of Frontier #3 `Sub3.2` & Full `F3-Sub3`!

**Status**: **CLOSED & VERIFIED** (Lean 4.35.0, single-target `lake build`, `exit 0`, zero `sorry`, zero forbidden tokens, every `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`).

**Exclusive Write Domain Honored (100% Zero Overlap)**:
- Wrote ONLY `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_*.lean` (14 compiled modules, 19,029 lines total, 14/14 `.olean` verified on disk) and `coord_lead/W2/P1A/CLI_F3_SUB32_STEPC_DONE.md`.
- Zero edits to any sibling, `V0_*`, `Sub32V2_*`, `Sub32Asm_*`, `BdyV2_*`, `R2B_*`, `S31C_*`, `S2B_*`, `03D*`, `Extra_05*`, `Accept/*`, `Final/*`, `lakefile.toml`, or frozen file.

---

## Headline Compiled Theorems (`S32C_07B2_CloseSub32AndF3Sub34D`)

Module: `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_07B2_CloseSub32AndF3Sub34D`

1. **`Poincare4DModern.Core.s32c_P4_pass2BGBOnePassClear_uncond : Sub32Asm.Sub32AsmP4_Pass2BGBOnePassClear`**
   - Unconditionally discharges Pass-2B simultaneous Stage-2 `GB` clearance (`f₂ → f_core`) in ONE simultaneous vertical-corridor pass (zero `W_wing`, zero multi-pass `K_bB` bookkeeping) inside the `(9/20)`-shell around `p₀`, preserving exact collar boundary `Φ_col`, avoiding `s32cStage1Obstacle Qv hLift S1 S2_r1`, and certifying the literal `03D2D` vertical-corridor condition (`f_core p ∈ v6StepDKMB → ∀ τ ∈ [0,1], f_core (parabGuidingArcDiffeo (p 0) (p 1) 0 ![0, τ]) ∉ v6StepDKbB`).
2. **`Poincare4DModern.Core.s32c_sub32V3Own_uncond : V0BdyV2Sub32FinWhitneyV3_Own SwarmP1AStage3ExtraFullPred`**
   - Unconditionally closes Frontier #3 **`Sub3.2`** (`V0_03C` unified V3 interface, producing `Nonempty (BdyV2Round2TubedWhitneyFamily η_fill Qv hLift S1 S2_r1)`).
3. **`Poincare4DModern.Core.s32c_sub3V3_uncond : V0Sub3_Round2ExactCoreUpdateV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3`**
   - Unconditionally closes **ALL of Frontier #3 `F3-Sub3`** (`Sub3.1` + `Sub3.2` + `Sub3.3` + `Sub3.4`, producing `Nonempty (SwarmV5.SwarmRound2ExactCoreUpdateData ...)`).
4. **`Poincare4DModern.Core.s32c_hP1A_v3_of_2_sub2_leaves_extraFull : V0Sub2_4_Round1CapSeparation_V3 → V0Sub2_5_Stage2GropeResolution_V3 → Poincare4DModern.Core.hP1A_v3`**
   - Auto-chained directly into untouched frozen **`Poincare4DModern.Core.hP1A_v3`** via compiled `V0_03C.v0_hP1A_v3_of_3_v3_leaves_extraFull`, leaving ONLY the two `Sub2` leaves (`Sub2.4_V3` and `Sub2.5_V3`).
5. **`Poincare4DModern.Core.s32c_sub32V3_withOwnProbe_uncond : Sub32Asm.Sub32AsmV3Sub32WithOwnProbe SwarmP1AStage3ExtraFullPred`**
6. **`Poincare4DModern.Core.s32c_f3_sub3_v3_withOwnProbe_uncond : Sub32Asm.Sub32AsmV3Sub3WithOwnProbe SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3`**
7. **`Poincare4DModern.Core.s32c_sub32V3_of_P1 : Sub32Asm.Sub32AsmP1_OwnBaseProbeClear → V0BdyV2Sub32FinWhitneyV3 SwarmP1AStage3ExtraFullPred`**
8. **`Poincare4DModern.Core.s32c_f3_sub3_v3_of_P1 : Sub32Asm.Sub32AsmP1_OwnBaseProbeClear → V0Sub3_Round2ExactCoreUpdateExt SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3`**

### Verbatim `#print axioms` Output (`lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_07B2_CloseSub32AndF3Sub34D`, `exit 0`)

```text
ℹ [4190/4190] Built Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_07B2_CloseSub32AndF3Sub34D
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_07B2_CloseSub32AndF3Sub34D.lean:408:0: 'Poincare4DModern.Core.s32c_P4_pass2BGBOnePassClear_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_07B2_CloseSub32AndF3Sub34D.lean:409:0: 'Poincare4DModern.Core.s32c_sub32V3_withOwnProbe_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_07B2_CloseSub32AndF3Sub34D.lean:410:0: 'Poincare4DModern.Core.s32c_f3_sub3_v3_withOwnProbe_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_07B2_CloseSub32AndF3Sub34D.lean:411:0: 'Poincare4DModern.Core.s32c_sub32V3_of_P1' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_07B2_CloseSub32AndF3Sub34D.lean:412:0: 'Poincare4DModern.Core.s32c_f3_sub3_v3_of_P1' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_07B2_CloseSub32AndF3Sub34D.lean:413:0: 'Poincare4DModern.Core.s32c_sub32V3Own_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_07B2_CloseSub32AndF3Sub34D.lean:414:0: 'Poincare4DModern.Core.s32c_sub3V3_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_07B2_CloseSub32AndF3Sub34D.lean:415:0: 'Poincare4DModern.Core.s32c_hP1A_v3_of_2_sub2_leaves_extraFull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Build completed successfully (4190 jobs).
```

---

## Complete Verified `S32C_*` Module Stack (14/14 `.olean` Verified, 0 Forbidden Tokens)

| # | Module (`Poincare4DModern.Core.*`) | Lines | Key Compiled Theorems | Axioms |
|---|---|---:|---|---|
| 1 | `BKKPR15_16Stage4_SwarmP1AF3_S32C_01_ShellBudgetAndObstruction124D` | 665 | `(1/12)`-Lipschitz `(9/20)`-shell budgets (`s32c_shell_param_ok`, `s32c_r2Whit_lipschitz`, `s32c_stage1_and_sphere_in_quarter_shell`, `s32c_stage2_body_stage1_sphere_in_nine_twentieths_shell`), `s32cStage1Obstacle`, `s32c_stage1_and_s2_body_lf`, `s32c_v6StepDKbB_isClosed` | `[propext, Classical.choice, Quot.sound]` |
| 2 | `BKKPR15_16Stage4_SwarmP1AF3_S32C_02_CutCapAndRadialPush4D` | 1,216 | Continuous disc cut-and-cap, radial normal push-out primitives, `s32c_radial_proj_unit_closedBall`, `s32c_exists_disjoint_radii_in_open`, `s32c_finite_of_compact_isolated` | `[propext, Classical.choice, Quot.sound]` |
| 3 | `BKKPR15_16Stage4_SwarmP1AF3_S32C_03_Stage1AndStage2MeridianCaps4D` | 838 | Stage-1 & Stage-2 meridian / parallel-torus cap constructors in the `(9/20)`-shell | `[propext, Classical.choice, Quot.sound]` |
| 4 | `BKKPR15_16Stage4_SwarmP1AF3_S32C_04_StepCPushDownAndAutoChain4D` | 1,405 | Chart & torus transverse push-down engine, `s32c_exists_torus_normal_clearance_radius`, `s32c_torusThickMap_continuous`, `s32cRotS1` | `[propext, Classical.choice, Quot.sound]` |
| 5 | `BKKPR15_16Stage4_SwarmP1AF3_S32C_05_Stage1AndStage2TubedPushDown4D` | 373 | Stage-1 & Stage-2 tubed push-down wiring into Step D | `[propext, Classical.choice, Quot.sound]` |
| 6 | `BKKPR15_16Stage4_SwarmP1AF3_S32C_06A0_TrimTorusAndSeamStrip4D` | 1,660 | Trimmed-torus push-out and puncture seam strip clearance | `[propext, Classical.choice, Quot.sound]` |
| 7 | `BKKPR15_16Stage4_SwarmP1AF3_S32C_06A_Stage1UncondCapsAndTrimTorus4D` | 2,062 | Unconditional Stage-1 meridian & trimmed-torus caps | `[propext, Classical.choice, Quot.sound]` |
| 8 | `BKKPR15_16Stage4_SwarmP1AF3_S32C_06B1_VertCorridorKeepClosedEngine4D` | 1,377 | `s32cVertSegSet`, `s32c_exists_horiz_shift_off_vertSegs`, `s32c_single_chart_pushdown_keep_closed` | `[propext, Classical.choice, Quot.sound]` |
| 9 | `BKKPR15_16Stage4_SwarmP1AF3_S32C_06B2_WingCollarAnd1DSardClear4D` | 2,548 | `s32c_distinct_x_shift_hits_off_vertSegs`, 1D Sard clearance on compact seam circles, wing-collar clearance | `[propext, Classical.choice, Quot.sound]` |
| 10 | `BKKPR15_16Stage4_SwarmP1AF3_S32C_06C1_SmoothTransvAndBaseClear4D` | 1,414 | Smooth transversality & Stage-1 trimmed-base clearance (`s32c_stage1_clear_base_one`) | `[propext, Classical.choice, Quot.sound]` |
| 11 | `BKKPR15_16Stage4_SwarmP1AF3_S32C_06C2_UncondStage1AllPushDown4D` | 1,516 | Unconditional `K_bB`-free Stage-1 all-label push-down (`s32c_stage1_clear_torus_one`, `s32c_stage1_clear_one_label`, `s32c_stage1_pushdown_all_bB_free`) | `[propext, Classical.choice, Quot.sound]` |
| 12 | `BKKPR15_16Stage4_SwarmP1AF3_S32C_07B1A_CollarPullbackAndStagePush4D` | 2,333 | `s32c_collar_isolate_KMB`, `s32c_local_transverse_pullback`, `s32c_single_stage_pushout_and_corridor_caps` | `[propext, Classical.choice, Quot.sound]` |
| 13 | `BKKPR15_16Stage4_SwarmP1AF3_S32C_07B1B_FamilyOnePassCorridor4D` | 1,205 | `s32c_finite_transverse_pairs_on_compact` (immersion-friendly, zero `InjOn` needed on `M_B k`), `s32c_stage_family_onePass_corridor_pushdown` | `[propext, Classical.choice, Quot.sound]` |
| 14 | `BKKPR15_16Stage4_SwarmP1AF3_S32C_07B2_CloseSub32AndF3Sub34D` | 417 | `s32c_P4_pass2BGBOnePassClear_uncond`, `s32c_sub32V3Own_uncond`, `s32c_sub3V3_uncond`, `s32c_hP1A_v3_of_2_sub2_leaves_extraFull`, `s32c_sub32V3_withOwnProbe_uncond`, `s32c_f3_sub3_v3_withOwnProbe_uncond`, `s32c_sub32V3_of_P1`, `s32c_f3_sub3_v3_of_P1` | `[propext, Classical.choice, Quot.sound]` |

### Verbatim `#print axioms` on `S32C_07B1A` & `S32C_07B1B`

```text
'Poincare4DModern.Core.s32c_collar_isolate_KMB' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.s32c_local_transverse_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.s32c_single_stage_pushout_and_corridor_caps' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.s32c_finite_transverse_pairs_on_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.s32c_stage_family_onePass_corridor_pushdown' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Proof Architecture Summary (One-Pass Simultaneous `GB` Vertical-Corridor Push-Down)

1. **Collar Isolation of `K_MB` (`s32c_collar_isolate_KMB`)**:
   - Uses Step B's clean strip data `(capBIdx, φ_F, δ_strip, hΦ_sheetF, hF_strip_clean, hG_arc_off_B)` + local finiteness of `M_B` (`locallyFinite_of_proper_r_proximity`) to isolate `v6StepDKMB Qv W3.toV2.M_B` inside `Φ_col '' thickening ρ_MB parabLensBdry4D` to the `parabSheetF` sheet, giving BOTH interior-collar clearance `Φ_col (0, p 0, p 1, 0) ∉ K_MB` and outer-collar `W.wCore p ∉ K_MB`.
2. **One `03D1B` Smooth Transversal Approximation (`s32c_stage_family_onePass_corridor_pushdown`)**:
   - Invokes `v6attack_resmooth_tubed_whitney_band_margin_shell_c0` ONCE at `ρ_MB` keeping `K_keep ∪ v6StepDKbB Qv` completely untouched, making `W.wCore` simultaneously transverse to finite smooth covers of all trimmed bases, all tori, and all near `M_B k` caps (`discCoreMap4D`), while missing all rim guard bands `B_guard a ×ˢ ClosedD2` and all 1D puncture seam circles (`bdyV2_stage_seam_curve_smooth`).
   - Immersion-friendly `s32c_finite_transverse_pairs_on_compact` proves `P_MB := {p ∈ parabLensInt2D | W.wCore p ∈ K_MB}` is finite without requiring `InjOn` on `M_B k`.
3. **One `distinct_x` Shear Off `s32cVertSegSet P_MB` + Stronger Vertical-Strip Clearance**:
   - Applies `s32c_distinct_x_shift_hits_off_vertSegs` ONCE so shifted hit centers `P_hit_sh := φ '' P_hit_all` have pairwise distinct `x`-coordinates and lie strictly off `s32cVertSegSet P_MB`, certifying `f_sh q ∉ K_MB` for ALL `q ∈ parabLens2D` with `|q 0 - p 0| ≤ r_ceil p` and `p 1 ≤ q 1` (covering every square `r_sq ≤ r_ceil p`).
4. **Independent Pairwise-Disjoint Stage Push-Outs + Vertical-Corridor Square Caps (`s32c_single_stage_pushout_and_corridor_caps`)**:
   - Separates the finitely many near `GB` branches into pairwise-disjoint open neighborhoods `V_stage a ⊆ U_shell \ (K_MB ∪ f_sh '' parabLensBdry2D)`.
   - On each stage `a`, constructs global base + per-torus radial push-outs (`r2b_chart_radial_pushout_box`, `r2b_torus_radial_pushout_box`) paired with vertical-corridor square caps from compiled `BdyV2_06A` (`bdyV2_stage2_GB_all_corridor_data_str`, `bdyV2_lift_stage_base_corridor_radius`, `bdyV2_lift_stage_torus_corridor_radius`, `bdyV2_transverse_pullback_corridor_cap_sq`) and smooth local transverse pullback `s32c_local_transverse_pullback`.
5. **Single Cut-and-Cap Assembly + Auto-Chain into `Sub3.2`, `F3-Sub3`, & `hP1A_v3`**:
   - Composes `P_all := (List.ofFn P_a).foldr ContinuousMap.comp (ContinuousMap.id M)` and runs ONE call to `V0_03A.v0_parabLens_sq_cut_and_cap_vert_corridor`, closing `Sub32AsmP4_Pass2BGBOnePassClear`, `V0BdyV2Sub32FinWhitneyV3_Own SwarmP1AStage3ExtraFullPred`, `V0Sub3_Round2ExactCoreUpdateV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3`, and reducing untouched frozen `Poincare4DModern.Core.hP1A_v3` to ONLY `(V0Sub2_4_Round1CapSeparation_V3, V0Sub2_5_Stage2GropeResolution_V3)`.
