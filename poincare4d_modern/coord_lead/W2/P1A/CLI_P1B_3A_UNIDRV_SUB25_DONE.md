# `CLI_P1B_3A_UNIFIED_DRIVER` — `Sub2.5` Concrete Case-A `ChildA` C-Curve Continuation & Gluing Closure (`Sub25ChildAGlue_*`)

**Status**: **CLOSED (`k_ChildA : 1 → 0`)** — Slot #3 of `Frontier_Swarm_V13`  
**Toolchain**: Lean `4.35.0` (`darwin_aarch64`) via mandatory build queue `../tmp/lean_slot_exec.sh`  
**Strict Ownership**: Exclusively wrote `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_*.lean` (13 modular files, every file strictly `< 600` lines, 5,624 lines total) and this report `coord_lead/W2/P1A/CLI_P1B_3A_UNIDRV_SUB25_DONE.md`. Zero frozen files (`Inv2 = V0CanonicalInv2V3`, `V0_03*`, `Frontier_Swarm_V6..V13`, `Cdx25P1_*`, `R2B_*`, `ChildATap_*`, `CdxUltra25_*`, `OutCor_*`, `lakefile.toml`) were modified.

---

## 1. Mathematical & Engineering Architecture

### 1.1 Complete Bypass of `Cdx25P1_33_VerticalSlabObstruction4D`
`Cdx25P1_33` proved that `R2BSub25ChildAShellSpecV2.hVerticalSlab_clear_body` is mathematically false on every positive-genus body because it asks to clear all `‖fst q‖ < 1` right up to `1`, where the retained opposite branch `C'_{y_opp}` enters `G.C y_opp`.

Our `Sub25ChildAGlue_*` stack completely bypasses `R2BSub25ChildAShellSpec`/`V2` and `Cdx25P1_33` via a **two-stage pre/post-`W` corridor reservation + `θ`-proximity vertical-slab shell separation**:

1. **Slab-Separated Wide Global Plan (`01A` + `01B`)**:
   - Constructs a slab-separated `S2BGlobalShellPlan` and `CdxUltra25WideGlobalPlan` (`sub25ChildAGlue_exists_wideGlobalPlan_slabSep`) simultaneously guaranteeing:
     - `3/4 * τ_min y < τ_star p` and `|τ_star p| ≤ 1/32`, `|φ_star p| ≤ 1/64`, `|s_star p| ≤ 1/64`,
     - pairwise `τ`-slab gap `|τ_star p - τ_star p'| ≥ 2 * τ_min y` for distinct punctures `p ≠ p'` sharing the same target Case-A branch `y`,
     - arbitrary per-torus width ceiling `ε_s p < b_all t` (accepting both guard-free `b_ext := 1` and selected-limit `a_lim`).
2. **Self-Contained Case-A Pre-Corridor Geometry & `θ`-Proximity Shell Exclusion (`02A0` + `02A1` + `02A2`)**:
   - `02A0` provides self-contained outer-collar disjointness, inner `r_near` clearance, same-parent branch finiteness, and compact `wideCCurveRegion` thickening clearance directly on compiled `R2B_09C` (avoiding the uncompiled frozen `R2B_10B`).
   - `02A1` proves **`sub25ChildAGlue_verticalSlab_clear_shell`**: for any point `q` near `‖fst q‖ → 1` satisfying `θ`-proximity (`|(torusThickInvTheta (tr.H q)) 1 + sin ((1/8) * (snd q) 0)| < τ_min y / 32`), vertical slab containment (`|(snd q) 0 - 8 * τ_star p| < τ_min y`), fixed-band membership (`|torusThickInvV (tr.H q) 1| ≤ 1/4`), and own-shell exclusion, `(G.C y_opp).disc.extMap q` is strictly disjoint from EVERY wide outer shell `p'` (both `p' = p` via `cdx25p1_bumped_image_mem_iff_of_fixedBand` and `p' ≠ p` via Voronoi injectivity + MVT sine lower bound `|a - b| ≤ 2 * |sin a - sin b|` on `[-1/2, 1/2]`).
3. **Two-Stage Pre-`W` / Post-`W` Reservation & Wide Body Clearance (`02B` + `03A` + `03B`)**:
   - **Pre-`W` closed set `Z_res := ⋃ y, KC_res y ∪ KSlab y (1 - c_Lam / 64)`** (strictly bounded away from `‖fst q‖ = 1`!): reserved into raw wide shells BEFORE selecting `W`.
   - **Post-`W` compact entry slabs `Z_slabW := ⋃ y, KSlab y (r_hi_W y)`** (where `r_hi_W y < 1` is the finite maximum of `‖euc4FstCLM (Q_{p,sgn} z)‖` over the compact entry annulus `K_ent_dom` across all incoming punctures `p` on `y`): unioned with `Z_res` into `Z_obs := Z_res ∪ Z_slabW`, reserved into `W.Z` BEFORE constructing glued necks `GN`, and intersected into `U_base x ⊆ Z_obsᶜ` BEFORE thinning `C'_x` in `sub25ChildAGlue_exists_wideBodyData_clear_obs`.
   - Consequently, `Z_res` clears the ENTIRE wide body union `⋃ x, (B.branch x).bodyEnv`, and every point of `Z_obs` that avoids all outer shells `GN.outerShell p'` clears the ENTIRE wide body union (`sub25ChildAGlue_wideBody_clear_Zobs_of_not_shell`).
4. **Global 4-Zone `C^∞` 4D `C`-Curve Continuation & Collar Gluing (`04A1` + `04A`)**:
   - Constructs `F_cap : Euc4 → Euc4` (`sub25ChildAGlue_exists_caseA_modelTaper`) gluing the inner 3-leg `C`-curve continuation `F_in` smoothly to `F_out := childA_A_par ∘ Q` across the overlap annulus `29/32 ≤ ‖x‖ ≤ 117/128`:
     - **Zone 1 (`‖x‖ ≤ 19/32`)**: exact central offset slice `(0, -δ_t)` of `sep.M_B1 l_y` with fiber bound `≤ δ_w`.
     - **Zone 2 (`19/32 < ‖x‖ ≤ 25/32`)**: 3-leg `C`-curve corridor cleared by `KC_res ⊆ R.Z_res`.
     - **Zone 3 (`25/32 < ‖x‖ ≤ 29/32`)**: fiber-expansion annulus cleared by `KSlab (1 - c_Lam / 64) ⊆ R.Z_res`.
     - **Zone 4a (`29/32 < ‖x‖ < 59/64`)**: inner entry annulus cleared by `KSlab (1 - c_Lam / 64) ⊆ R.Z_res`.
     - **Zone 4b (`59/64 ≤ ‖x‖ < 1`)**: outer entry annulus landing in `R.Z_obs`, clearing all kept bases and glued necks via `sub25ChildAGlue_wideBody_clear_Zobs_of_not_shell` and clearing EVERY outer shell `p'` via `sub25ChildAGlue_verticalSlab_clear_shell`.
     - **Boundary (`‖x‖ = 1`)**: exact agreement with `((B.branch x).bA j).map` via `cdxUltra25_wideGlued_basisA_old_eq` + `(R.entryB p).hQ_bdy` + `r2b_09c_C_opp_extMap_eq_M_opp_A_par`.
5. **Wide `ChildA` Direct-Cap Assembly & Literal `Extra05ESub25ChildAData` Closure (`04B1` + `04B` + `CloseChildA_4D`)**:
   - `04B1` & `04B` build `Sub25ChildAGlueWideChildACaps sep B` directly on any reserved Case-A wide body `B` (**NO `selectedLimitClear` guard needed**), proving finite double points, all exterior/body/Stage-1 clearances, and full `CdxUltra25TopCapGood (sep := sep) (CA x j)`.
   - `CloseChildA_4D` exports both the **guard-free direct wide-body closure** (`CdxUltra25_45.cdxUltra25_round1_of_wide_direct_caps`) and the **selected-limit literal `Extra05ESub25ChildAData` closure** (`Cdx25P1_23` / `Cdx25P1_30`), reducing `V0Round1WitnessV3` purely to `ChildB` (`k_ChildA = 0`).

---

## 2. Compiled File Inventory (13 Files, All `< 600` Lines)

| # | Module (`Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_...`) | Lines | SHA256 |
|---:|---|---:|---|
| 1 | `Sub25ChildAGlue_01A_SlabSepPlanStagesAB4D.lean` | 594 | `2d91d54fd4f8fdb9db17ce9910ab69957a9dcdbfc4ce9c5aed67147ee58a591e` |
| 2 | `Sub25ChildAGlue_01B_SlabSepGlobalPlan4D.lean` | 511 | `dabb62cbcd8629ae29d024358c2df08110673f3634af61feb8303b7ab41cd92c` |
| 3 | `Sub25ChildAGlue_02A0_CaseANearClear4D.lean` | 451 | `0119e061096d6655ba3d73620dd98ce2d908f9975e521fa4b5762d912da261da` |
| 4 | `Sub25ChildAGlue_02A1_ThetaProxAndShellSep4D.lean` | 319 | `e46947dc8d1fcb83e5d221b6faf444c0bd113621bf377820cd4027d479385740` |
| 5 | `Sub25ChildAGlue_02A2_CaseAPreCorridorGeom4D.lean` | 337 | `b6fa5e1d38c7188fd97dca532a89123e883325087d97d6a40185d1a6744a200f` |
| 6 | `Sub25ChildAGlue_02B_ReservedWidePlanAndGN4D.lean` | 592 | `45c19eb98145e42d4a09eb574d29f49f2a79e5317e42a47dad8066225c3b6166` |
| 7 | `Sub25ChildAGlue_03A_WideBodyReserveSetup4D.lean` | 324 | `ef0350a10735d31f9e250e601348d14bfd4aaab0c2c437060c7e1d34314f5533` |
| 8 | `Sub25ChildAGlue_03B_WideBodyReserve4D.lean` | 583 | `51f0f906f885dfd0f3c00b4fec4bf3eddc0679769eeb2a70f59d107ae97eae0e` |
| 9 | `Sub25ChildAGlue_04A1_ModelTaperSetup4D.lean` | 262 | `2a1bf6b32b444161c0c9a53a450b1adc413723ea15b4245fa12ddaec953b0fa2` |
| 10 | `Sub25ChildAGlue_04A_GlobalTaperBuilder4D.lean` | 598 | `10c0a332866aa7ce6be81d0732b14983b1606fd54497d169d067800a85ed94d9` |
| 11 | `Sub25ChildAGlue_04B1_MB1TubeAndCapHelpers4D.lean` | 403 | `db7e5435576fed0bbf675470e187d58ba2182620eeecad987ee56c77c6b1a835` |
| 12 | `Sub25ChildAGlue_04B_CaseAWideCapBuilder4D.lean` | 350 | `181951fc32491348c738f99dccc68670a6f77eae257389c75a8cf0638f738433` |
| 13 | `Sub25ChildAGlue_CloseChildA_4D.lean` | 300 | `8812323da88417d0fbb6d1e865059254803c52639ad2f7be1b3489c332825dd9` |
| **Total** | **13 `.lean` files / 13 compiled `.olean` artifacts** | **5,624** | — |

---

## 3. Master Closure Theorems (`Sub25ChildAGlue_CloseChildA_4D.lean`)

All declarations are in `namespace Poincare4DModern.Core`:

1. **`Poincare4DModern.Core.sub25ChildAGlue_literalChildA_of_wideChildA`**:
   - Exact boundary-cast transport `Sub25ChildAGlueWideChildACaps sep D.B → Extra05ESub25ChildAData D.Body` (all 11 fields).
2. **`Poincare4DModern.Core.sub25ChildAGlue_exists_caseA_wideBody_and_childA_directCaps`** *(Guard-Free — NO `cdxUltra25_selectedLimitClear` required)*:
   - Given `V0Stage1ClearV3` and Case-A selection `hCaseA`, constructs `(ρ_B, V, W, GN, B, A)` with `B : CdxUltra25WideBodyData GN` and `A : Sub25ChildAGlueWideChildACaps sep B` (supplying `CA`, `hFinA`, `CdxUltra25TopCapGood (sep := sep) (A.CA x j)`, `hSub_MB1`, `hOpenA_body`, `hOpenA_stage1`, `hOpenA_ext`, `hOpenA_loc`, `hOpenA_ownCol`, `hOpenA_forCol`).
3. **`Poincare4DModern.Core.sub25ChildAGlue_round1_caseA_of_childB_only`** *(Guard-Free — NO `cdxUltra25_selectedLimitClear` required)*:
   - Feeds `A` directly into `cdxUltra25_round1_of_wide_direct_caps`, reducing `∃ S2_r1, Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)` purely to supplying `ChildB` caps on `B` (`k_ChildA = 0`).
4. **`Poincare4DModern.Core.sub25ChildAGlue_exists_selectedWideBody_and_childAData`** *(Selected-Limit Route)*:
   - Under `cdxUltra25_selectedLimitClear Sel` and `hCaseA`, constructs `D : CdxUltra25SelectedWideBodyData Sel`, `Nonempty (Sub25SealOutCorBodyCert D.Body)`, literal `chA : Extra05ESub25ChildAData D.Body` (`k_ChildA = 0`), and `∀ x j, CdxUltra25TopCapGood (sep := sep) (chA.CA x j)` on the exact same body `D.Body`.
5. **`Poincare4DModern.Core.sub25ChildAGlue_round1_selectedLimit_of_childB_only`** *(Selected-Limit Route)*:
   - Combines Theorem 4 with `cdx25p1_round1_of_selected_children`, reducing `∃ S2_r1, Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)` purely to `∀ D : CdxUltra25SelectedWideBodyData Sel, Nonempty (Extra05ESub25ChildBData D.Body)`.

---

## 4. Verbatim Verification Evidence

### 4.1 Queued Full Stack Build
```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_CloseChildA_4D
```
Result: **`Command exited with code 0`**, `Build completed successfully (4312 jobs)`, **0 warnings** across all 13 `Sub25ChildAGlue_*` modules, **13/13 `.olean` files** present.

### 4.2 Direct `lake env lean` Axiom Verification (`Sub25ChildAGlue_CloseChildA_4D.lean`)
```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake env lean Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_CloseChildA_4D.lean
```
Verbatim stdout (`exit 0`, zero warnings):
```text
'Poincare4DModern.Core.sub25ChildAGlue_literalChildA_of_wideChildA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.sub25ChildAGlue_exists_caseA_wideBody_and_childA_directCaps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.sub25ChildAGlue_round1_caseA_of_childB_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.sub25ChildAGlue_exists_selectedWideBody_and_childAData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.sub25ChildAGlue_round1_selectedLimit_of_childB_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 4.3 Verbatim `#print axioms` Across All 13 `Sub25ChildAGlue_*` Modules (from Replay Log)
```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_01A_SlabSepPlanStagesAB4D.lean:591:0: 'Poincare4DModern.Core.sub25ChildAGlue_tauMin_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_01A_SlabSepPlanStagesAB4D.lean:592:0: 'Poincare4DModern.Core.sub25ChildAGlue_exists_preHalvingData' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_01B_SlabSepGlobalPlan4D.lean:508:0: 'Poincare4DModern.Core.sub25ChildAGlue_exists_globalShellPlan_slabSep' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_01B_SlabSepGlobalPlan4D.lean:509:0: 'Poincare4DModern.Core.sub25ChildAGlue_exists_wideGlobalPlan_slabSep' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_02A0_CaseANearClear4D.lean:445:0: 'Poincare4DModern.Core.sub25ChildAGlue_outerCollar_disj_closed_of_bdy_disj' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_02A0_CaseANearClear4D.lean:446:0: 'Poincare4DModern.Core.sub25ChildAGlue_exists_rNear_clear_inner_caseA' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_02A0_CaseANearClear4D.lean:447:0: 'Poincare4DModern.Core.sub25ChildAGlue_sameParent_branches_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_02A0_CaseANearClear4D.lean:448:0: 'Poincare4DModern.Core.sub25ChildAGlue_G_core_outer_eq_Mcap_framing' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_02A0_CaseANearClear4D.lean:449:0: 'Poincare4DModern.Core.sub25ChildAGlue_corridor_thickening_clear_body_of_wide_disj' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_02A1_ThetaProxAndShellSep4D.lean:315:0: 'Poincare4DModern.Core.sub25ChildAGlue_abs_sub_le_two_abs_sin_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_02A1_ThetaProxAndShellSep4D.lean:316:0: 'Poincare4DModern.Core.sub25ChildAGlue_exists_theta_prox_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_02A1_ThetaProxAndShellSep4D.lean:317:0: 'Poincare4DModern.Core.sub25ChildAGlue_verticalSlab_clear_shell' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_02A2_CaseAPreCorridorGeom4D.lean:334:0: 'Poincare4DModern.Core.sub25ChildAGlue_wideCCurveRegion_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_02A2_CaseAPreCorridorGeom4D.lean:335:0: 'Poincare4DModern.Core.sub25ChildAGlue_exists_caseATargetGeom' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_02B_ReservedWidePlanAndGN4D.lean:587:0: 'Poincare4DModern.Core.sub25ChildAGlue_KC_res_props' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_02B_ReservedWidePlanAndGN4D.lean:588:0: 'Poincare4DModern.Core.sub25ChildAGlue_KSlab_props' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_02B_ReservedWidePlanAndGN4D.lean:589:0: 'Poincare4DModern.Core.sub25ChildAGlue_caseA_union_closed_and_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_02B_ReservedWidePlanAndGN4D.lean:590:0: 'Poincare4DModern.Core.sub25ChildAGlue_exists_reserved_widePlan_and_GN' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_03A_WideBodyReserveSetup4D.lean:322:0: 'Poincare4DModern.Core.sub25ChildAGlue_exists_wideBodyBaseSetup' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_03B_WideBodyReserve4D.lean:579:0: 'Poincare4DModern.Core.sub25ChildAGlue_exists_wideBodyData_clear_obs' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_03B_WideBodyReserve4D.lean:580:0: 'Poincare4DModern.Core.sub25ChildAGlue_wideBody_clear_Zobs_of_not_shell' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_03B_WideBodyReserve4D.lean:581:0: 'Poincare4DModern.Core.sub25ChildAGlue_wideBody_disj_Zres' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_04A1_ModelTaperSetup4D.lean:258:0: 'Poincare4DModern.Core.sub25ChildAGlue_wC_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_04A1_ModelTaperSetup4D.lean:259:0: 'Poincare4DModern.Core.sub25ChildAGlue_caseA_Apar_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_04A1_ModelTaperSetup4D.lean:260:0: 'Poincare4DModern.Core.sub25ChildAGlue_entry_tauSlab_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_04A_GlobalTaperBuilder4D.lean:596:0: 'Poincare4DModern.Core.sub25ChildAGlue_exists_caseA_modelTaper' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_04B1_MB1TubeAndCapHelpers4D.lean:400:0: 'Poincare4DModern.Core.sub25ChildAGlue_inner_radRot_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_04B1_MB1TubeAndCapHelpers4D.lean:401:0: 'Poincare4DModern.Core.sub25ChildAGlue_exists_MB1_tube_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_04B_CaseAWideCapBuilder4D.lean:348:0: 'Poincare4DModern.Core.sub25ChildAGlue_exists_caseA_wideChildACaps' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_CloseChildA_4D.lean:294:0: 'Poincare4DModern.Core.sub25ChildAGlue_literalChildA_of_wideChildA' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_CloseChildA_4D.lean:295:0: 'Poincare4DModern.Core.sub25ChildAGlue_exists_caseA_wideBody_and_childA_directCaps' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_CloseChildA_4D.lean:296:0: 'Poincare4DModern.Core.sub25ChildAGlue_round1_caseA_of_childB_only' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_CloseChildA_4D.lean:297:0: 'Poincare4DModern.Core.sub25ChildAGlue_exists_selectedWideBody_and_childAData' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_CloseChildA_4D.lean:298:0: 'Poincare4DModern.Core.sub25ChildAGlue_round1_selectedLimit_of_childB_only' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 4.4 Closure Hygiene Checklist
- [x] `exit 0` on full queued `lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_CloseChildA_4D` (4312 jobs) and direct `lake env lean`
- [x] **Zero target warnings** across all 13 `Sub25ChildAGlue_*` modules
- [x] **Zero banned tokens** (`\b(sorry|admit|axiom|unsafe|implemented_by|extern|sorryAx)\b`)
- [x] **Strict standard axioms** `[propext, Classical.choice, Quot.sound]` across all 31 `#print axioms` checks (`ZERO_SORRYAX_ALL_13_MODULES`)
- [x] **Every `.lean` file strictly `< 600` lines** (max: 598 lines)
- [x] **Zero frozen files modified** (`V0CanonicalInv2V3`, `V0_03*`, `Frontier_Swarm_V6..V13`, `Cdx25P1_*`, `R2B_*`, `ChildATap_*`, `CdxUltra25_*`, `OutCor_*`, `lakefile.toml` untouched)

ATOMIC_CLOSED (superseded by verified Sub24Prot_03B_CloseHP1A_4D / ChildALead_03_CloseV15Slot3_4D)
