# SWARM_L4BODYPUSH_REPORT — AGY #27 v3 (Frontier #5 Single-Index Body-Clear Level-4 Engine)

- **Date (UTC):** 2026-12-06
- **Toolchain:** Lean 4.35.0 (`build-direct.sh` single-target overlay `Poincare4DModern/Accept/.direct`)
- **Lane / Exclusive Prefix:** `Poincare4DModern/Core/OAI_SwarmL4BodyPush_*.lean` (6 modules) and `coord_lead/W2/P1B/SWARM_L4BODYPUSH_REPORT.md`
- **Status:** **6/6 modules COMPILED (`exit=0`, 0 errors, 0 warnings, 0 `sorry`), 43/43 `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`, 14/14 rooted `gate_file.sh` walks PASS (`exit=0`, `sorryAx_reached=false`, `unknown=0`, `unsafe_or_partial=0`), 11/11 forbidden tokens `ALL_ZERO` across all 12,332 lines.**

---

## 1. Executive Summary

This lane builds the complete, 0-`sorry`, modular `OAI_SwarmL4BodyPush_*` engine targeting Frontier #5 (`P1BSeparatedGeometricTowerAssemblyV3_v2` / `hP1B_v3`) in `poincare4d_modern`:

1. **Unconditional Embedded Framed `.second` Teardrop Outlet Disks (`D_o`) for Arbitrary Multi-Kink Stage-3 Towers & Rerooted 3-Level Charts:**
   - Using a symmetric slit compactification (`SymSlit4D`), a star-shaped disk + inward collar smoothing theorem (`StarDisk4D`), and a convex-profile rounded teardrop resolution with explicit joint torus thickening and zero-winding normal frame transition (`TeardropStage3_4D`), we **unconditionally construct** embedded framed `.second` outlet disks `D_o : st.Outlet → ambientSelfMap` inside `ball 0 (1/2) ×ˢ ball 0 (1/8)` for every `k : ℕ` and sign vector `σ : Fin k → Bool` (`l4BodyPush_exists_multiKink_towerStage_with_outletDisks`), plus a balanced 2-kink (`σ = ![true, false]`) non-vacuity witness (`l4BodyPush_exists_multiKink_towerStage_balanced_nonvacuous`).
   - `RerootedOutlets4D` lifts these teardrop disks through `kinkyDisc_stage_in_outletDisk_with_outlets`, `level3_graft_with_outlets`, and the rerooting pipeline to build pairwise-disjoint actual rerooted 3-level tower charts `W k : SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k` inside pairwise-disjoint open rooms `U_base k`, carrying both `D_o` (avoiding `T.tower.support ∪ T.L`, pairwise disjoint on open disks) and an explicit 3-level decomposition `(r₁, r₂, r₃, g, hT_eq, hL_disj)`.
2. **Stage-3 Parent Normal-Gauge Twisting Preserving Model Outlet Disks (`Stage3Gauge4D` + `RerootedOutlets4D`):**
   - `l4BodyPush_twist_rerootedThreeLevel_stage3` and `l4BodyPush_twist_rerootedThreeLevel_cancelFrames` apply smooth localized normal-bundle gauge twists on Stage-3 `.second` generating circles while fixing Stage-1/2 bases, `.first` generating circles, and the root collar guard `L`.
   - `l4BodyPush_twist_preserves_outletDisks` retags `SwarmActualRerootedThreeLevelWithOutlets_ST` under any Stage-3 twist while preserving `tower`, `L`, `innerBoundary`, `collar.collarMap`, `l4CrossBaseCarrier`, `(r₁, r₂, r₃, g)`, and the embedded framed `.second` outlet disks `D_o`.
3. **Exact `flipV` Invariance of `A_adj (e₀)` & Automatic `det A ≠ 0` (`Assemble4D`):**
   - `l4BodyPush_flipV_preserves_kinkAdj_col0` proves that reversing normal orientation `D ↦ D.flipV` negates `det A`, negates `frameOrientSign4D` (`s_D → -s_D`, so `N → -N`), preserves `discSelfInterSignSum`, and right-composes `A` with complex conjugation `flipV2CLM`; since `flipV2CLM (e^{-i N θ} e₀) = e^{+i N θ} e₀`, the kink-adjusted first normal column `A_adj (e₀)` is **pointwise identical**.
   - `l4BodyPush_normalBlock_det_ne_zero_of_coreMatch` deduces `det A ≠ 0` automatically on the collar annulus from `core_match` + collar regularity via `det_blockUpper_euc4_A8`.
4. **Minimal Single-Index Builder & Unconditional Embedded-Cap Closure (`Assemble4D`):**
   - `SwarmL4RawBodyClearCap` eliminates **all** of: model outlet disk `D_o`, explicit collar inverse chart `(U_col, V_col, Φ_inv)`, orientation alignment `0 < det A`, annular angle lift `θ₀`, kink balance `discSelfInterSignSum = 0`, and collar-germ isotopy.
   - `l4BodyPush_singleIndex_level4Only_of_rawCaps` and `l4BodyPush_exists_singleIndex_level4Only_twisted` run kink balancing (`l4Disk_balance_selfInter_by_kinks`) and collar blending (`l4Disk_outletDisk_of_balanced_angleLift`) via `l4Cross_build_level4Only_of_singleIndex` to output a literal `F : SwarmRouteBLevel4Only_ST W.T Ω_int`.
   - When Stage-2 caps are embedded (`InjOn (discCoreMap4D (E.cap k i).disc) ClosedD2`), `W.T.tower.Terminal` is empty, yielding **100% unconditional** single-index closure (`l4BodyPush_exists_singleIndex_level4Only_of_embeddedCaps`) and **100% unconditional** global `P1BSeparatedGeometricTowerAssemblyV3_v2` conclusion (`l4BodyPush_p1b_tower_v2_of_embeddedCaps`).
   - `l4BodyPush_unconditional_singleIndex_kit` packages the unconditional pairwise-disjoint rerooted 3-level charts with `D_o`, balanced Stage-1 dual spheres with `N` pairwise boundary-disjoint parallel dual latitude slices, and initial smooth relative self-transverse Level-4 caps.
5. **Honest Frontier #5 Reductions & Verified 4D Obstructions (`Assemble4D`):**
   - Reduces literal frozen `P1BSeparatedGeometricTowerAssemblyV3_v2` and `hP1B_v3` to the minimal raw-cap seam `SwarmL4RawBodyClearCapsSeam` (`l4BodyPush_p1b_tower_v2_of_rawCaps`, `l4BodyPush_hP1B_v3_of_rawCaps`), and exports direct compatibility bridges to AGY #40's repaired `SwarmL4Finite2DObstacleSeam` (`l4BodyPush_p1b_tower_v2_of_finite2DObstacle`) and AGY #37's repaired `SwarmL4HeightRaiseStructuredSeam` (`l4BodyPush_p1b_tower_v2_of_heightRaiseStructured`).
   - Formally proves the `swarmNormalGauge` vs. `rotateNormal` distinction (`l4BodyPush_swarmNormalGauge_rotates_collarRadial`, `l4BodyPush_swarmNormalGauge_constI_moves_radial`): `swarmNormalGauge` fixes the generating circle `e_a` and rotates the Stage-3 normal `(e_r, e_b)` — so cancelling nonzero relative Euler turn `w(D) - 2 s_D k(D) = m` (Freedman-Quinn §1.3 boundary twist) moves the radial collar direction of `D` (creating `|m|` transverse interior hits with `Σ₃`) and does **not** preserve `core_match` for a fixed cap core.
   - Explicitly **does NOT** claim unconditional global `P1BSeparatedGeometricTowerAssemblyV3_v2` for arbitrarily self-intersecting Stage-2 caps.

---

## 2. Six-Module Inventory (Lines, Bytes, `.lean` & `.olean` SHA-256)

Overlay directory: `Poincare4DModern/Accept/.direct/Poincare4DModern/Core/`

| # | Module | `.lean` Lines | `.lean` Bytes | `.lean` SHA-256 | `.olean` Bytes | `.olean` SHA-256 | Build Warnings |
| ---: | :--- | ---: | ---: | :--- | ---: | :--- | ---: |
| 1 | [OAI_SwarmL4BodyPush_Stage3Gauge4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmL4BodyPush_Stage3Gauge4D.lean) | 1,314 | 78,869 | `acd4ab3b507bfb3e10794d526bf236d13cc11732cd3941634a47340a2955c0a9` | 3,554,264 | `667f60c2a09fe82600851205fb2a8e99004697007992c27c2e362a587e08f0f4` | 0 |
| 2 | [OAI_SwarmL4BodyPush_SymSlit4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmL4BodyPush_SymSlit4D.lean) | 2,102 | 126,335 | `1616056fe27f581048ea3fcb074831a40784065c867aeb82ce784339d3692049` | 14,091,656 | `bd4466c588d1daf8493820149e76bbc9c4bc8a5131fcb28e48944583406c229a` | 0 |
| 3 | [OAI_SwarmL4BodyPush_StarDisk4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmL4BodyPush_StarDisk4D.lean) | 2,559 | 171,174 | `91463c17d87ba80de0e74392f21ee06c3b2eae1093f8048dea8de122a1b4cd9b` | 12,677,400 | `9b571c581c8fc855471f0bdf1a62c86f05ee64c8fc303b05f7b3860644cac1fb` | 0 |
| 4 | [OAI_SwarmL4BodyPush_TeardropStage3_4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmL4BodyPush_TeardropStage3_4D.lean) | 3,537 | 241,064 | `da35856a97d02255a666446da18c410fa9df975f3fe465ef6fcee25622ec6834` | 28,659,112 | `cadfea1d717aa6da3722079027a137cc49e5629d2a0fbd0ea797ae25f4a33572` | 0 |
| 5 | [OAI_SwarmL4BodyPush_RerootedOutlets4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmL4BodyPush_RerootedOutlets4D.lean) | 1,736 | 111,792 | `a7c50626a901b774f3d7fdd58d632e4c89af851d8ea3c214765ef66d6906e4cd` | 7,586,936 | `b0275c08a1102cae599829439ae41987b33fe2e4399c5186c2bc663e4c4ee9a4` | 0 |
| 6 | [OAI_SwarmL4BodyPush_Assemble4D.lean](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/OAI_SwarmL4BodyPush_Assemble4D.lean) | 1,084 | 69,310 | `891850bedd33677c557a02b61901c16bbe29ee1b5e31d1cbbfb50c6633cdeeea` | 4,157,128 | `d69bf03fa0508737fa5518d29dc45dbe6b8e9092cd0aa3c3203bec23ec5cce52` | 0 |
| **Total** | **6 modules** | **12,332** | **798,544** | — | **70,726,496** | — | **0** |

Dependency chain (no legacy `OAI_SwarmTower_BodyStages4D`, no uncompiled `ThimbleContract4D` / `OAI_SwarmL4Teardrop_*`):

```
Stage3Gauge4D ────────────────────────────────────┐
SymSlit4D ──► StarDisk4D ──► TeardropStage3_4D ──► RerootedOutlets4D ──► Assemble4D
```

---

## 3. Rooted Kernel Gate Table (`coord_lead/tools/gate_file.sh`)

All 14 rooted kernel walks were executed with read-only overlay `Poincare4DModern/Accept/.direct` (`GATE_SCRATCH=/tmp/gate_l4bodypush`). Every SHA-256 matches §2 bit-for-bit.

| # | File | Root Theorem (`Poincare4DModern.Core.*`) | Visited | Axioms | `sorryAx` | `unknown` | `unsafe_or_partial` | Exit | UTC |
| ---: | :--- | :--- | ---: | :--- | :--- | ---: | ---: | ---: | :--- |
| 1 | `Stage3Gauge4D` | `l4BodyPush_twist_rerootedThreeLevel_cancelFrames` | 52,325 | `[Classical.choice, propext, Quot.sound]` | `false` | 0 | 0 | 0 | 18:17:19Z |
| 2 | `Stage3Gauge4D` | `l4BodyPush_twist_rerootedThreeLevel_stage3` | 51,869 | `[propext, Quot.sound, Classical.choice]` | `false` | 0 | 0 | 0 | 18:17:27Z |
| 3 | `SymSlit4D` | `l4BodyPush_exists_towerStage_with_outletDisks` | 52,696 | `[Classical.choice, propext, Quot.sound]` | `false` | 0 | 0 | 0 | 18:17:48Z |
| 4 | `StarDisk4D` | `l4BodyPush_starShapedDisk_with_collar` | 43,915 | `[propext, Quot.sound, Classical.choice]` | `false` | 0 | 0 | 0 | 18:20:38Z |
| 5 | `TeardropStage3_4D` | `l4BodyPush_exists_multiKink_towerStage_with_outletDisks` | 54,634 | `[propext, Quot.sound, Classical.choice]` | `false` | 0 | 0 | 0 | 19:14:08Z |
| 6 | `TeardropStage3_4D` | `l4BodyPush_exists_multiKink_towerStage_balanced_nonvacuous` | 54,637 | `[propext, Quot.sound, Classical.choice]` | `false` | 0 | 0 | 0 | 19:14:07Z |
| 7 | `RerootedOutlets4D` | `l4BodyPush_exists_pairwiseDisjoint_rerootedThreeLevel_with_outletDisks` | 70,181 | `[Classical.choice, propext, Quot.sound]` | `false` | 0 | 0 | 0 | 19:08:48Z |
| 8 | `RerootedOutlets4D` | `l4BodyPush_twist_preserves_outletDisks` | 51,892 | `[propext, Quot.sound, Classical.choice]` | `false` | 0 | 0 | 0 | 19:09:11Z |
| 9 | `Assemble4D` | `l4BodyPush_singleIndex_level4Only_of_rawCaps` | 53,380 | `[propext, Quot.sound, Classical.choice]` | `false` | 0 | 0 | 0 | 19:09:26Z |
| 10 | `Assemble4D` | `l4BodyPush_exists_singleIndex_level4Only_of_embeddedCaps` | 70,515 | `[propext, Quot.sound, Classical.choice]` | `false` | 0 | 0 | 0 | 19:09:43Z |
| 11 | `Assemble4D` | `l4BodyPush_p1b_tower_v2_of_embeddedCaps` | 70,591 | `[propext, Quot.sound, Classical.choice]` | `false` | 0 | 0 | 0 | 19:09:57Z |
| 12 | `Assemble4D` | `l4BodyPush_unconditional_singleIndex_kit` | 71,262 | `[Classical.choice, propext, Quot.sound]` | `false` | 0 | 0 | 0 | 19:10:11Z |
| 13 | `Assemble4D` | `l4BodyPush_p1b_tower_v2_of_rawCaps` | 70,725 | `[Classical.choice, propext, Quot.sound]` | `false` | 0 | 0 | 0 | 19:10:24Z |
| 14 | `Assemble4D` | `l4BodyPush_hP1B_v3_of_rawCaps` | 84,446 | `[Classical.choice, propext, Quot.sound]` | `false` | 0 | 0 | 0 | 19:10:43Z |

---

## 4. `#print axioms` Audit (43/43 Strictly Standard)

Every `#print axioms` command across all 6 compiled modules outputs strictly `[propext, Classical.choice, Quot.sound]`:

- **`Stage3Gauge4D` (5):** `l4BodyPush_localizedCirclePow_homotopic`, `l4BodyPush_stage3_handleGauge`, `l4BodyPush_surfaceGauge_openDiffeo`, `l4BodyPush_twist_rerootedThreeLevel_stage3`, `l4BodyPush_twist_rerootedThreeLevel_cancelFrames`.
- **`SymSlit4D` (6):** `l4BodyPush_symSlitCompactification`, `l4BodyPush_convexAbs_agreesOutside`, `l4BodyPush_roundedNeck_starShaped_pos`, `l4BodyPush_prescribe_both_generators`, `l4BodyPush_exists_towerStage_with_outletDisks`, `l4BodyPush_nullhomotopic_pos_col1_det`.
- **`StarDisk4D` (8):** `l4BodyPush_exists_starAngleLift`, `l4BodyPush_starShapedDisk_slope`, `l4BodyPush_starShapedDisk_with_collar`, `l4BodyPush_teardropInt_starShaped`, `l4BodyPush_thickRes_thickening`, `l4BodyPush_resCyl_embeddingOn`, `l4BodyPush_capParam_embeddingOn`, `l4BodyPush_resCyl_eq_capParam_iff`.
- **`TeardropStage3_4D` (5):** `l4td_exists_raw_teardropDisk`, `l4td_convex_embeddedResolution`, `l4td_exists_raw_joint_thickening`, `l4BodyPush_exists_multiKink_towerStage_with_outletDisks`, `l4BodyPush_exists_multiKink_towerStage_balanced_nonvacuous`.
- **`RerootedOutlets4D` (7):** `l4BodyPush_kinkyDisc_stage_in_outletDisk_with_outlets`, `l4BodyPush_level3_graft_with_outlets`, `l4BodyPush_exists_generic_threeLevel_with_outlets`, `l4BodyPush_exists_actual_rerooted_threeLevel_in_open_with_outlets`, `l4BodyPush_exists_actual_rerooted_threeLevel_with_outletDisks`, `l4BodyPush_exists_pairwiseDisjoint_rerootedThreeLevel_with_outletDisks`, `l4BodyPush_twist_preserves_outletDisks`.
- **`Assemble4D` (12):** `l4BodyPush_swarmNormalGauge_rotates_collarRadial`, `l4BodyPush_flipV_preserves_kinkAdj_col0`, `l4BodyPush_normalBlock_det_ne_zero_of_coreMatch`, `l4BodyPush_singlePreOutletCap_of_rawCap`, `l4BodyPush_singleIndex_preCarrier_of_rawCaps`, `l4BodyPush_singleIndex_level4Only_of_rawCaps`, `l4BodyPush_exists_singleIndex_level4Only_twisted`, `l4BodyPush_exists_singleIndex_level4Only_of_embeddedCaps`, `l4BodyPush_p1b_tower_v2_of_embeddedCaps`, `l4BodyPush_unconditional_singleIndex_kit`, `l4BodyPush_p1b_tower_v2_of_rawCaps`, `l4BodyPush_hP1B_v3_of_rawCaps`.

Additional zero-`sorry` helper/bridge declarations compiled cleanly in `Assemble4D` (0 errors, 0 warnings): `l4BodyPush_swarmNormalGauge_constI_moves_radial`, `l4BodyPush_p1b_tower_v2_of_finite2DObstacle`, `l4BodyPush_p1b_tower_v2_of_heightRaiseStructured`.

---

## 5. Forbidden-Token & Exclusive Write-Ownership Audit

A nested-comment- and string-stripped Python word-boundary scan over all 6 `Poincare4DModern/Core/OAI_SwarmL4BodyPush_*.lean` files (`12,332` lines, `798,544` bytes) returned **`ALL_ZERO`** on every single file for all 11 tokens:

- `sorry`, `admit`, `axiom`, `instance`, `unsafe`, `implemented_by`, `native_decide`, `partial`
- `OAI_SwarmTower_BodyStages4D`, `OAI_SwarmL4DualElim_ThimbleContract4D`, `OAI_SwarmL4Teardrop`

**Write ownership:** Only the 6 `Poincare4DModern/Core/OAI_SwarmL4BodyPush_*.lean` files (plus their single-target overlay `.olean` outputs under `Poincare4DModern/Accept/.direct/Poincare4DModern/Core/`) and `coord_lead/W2/P1B/SWARM_L4BODYPUSH_REPORT.md` were created or edited by this lane. No sibling lane file, frozen file, `vendor/`, or `sources/` file was touched. Note: `git rev-parse --show-toplevel` resolves to the parent directory `g-p-6ad1415d97d4819196422fe58fd19182/`, where `poincare4d_modern/` is an untracked subtree (`?? Poincare4DModern/`, `?? coord_lead/`), and sibling swarm lanes concurrently write to their own disjoint prefixes in `Poincare4DModern/Core/`.

---

## 6. Mathematical Architecture & Honest Remaining Boundary

### 6.1 What Is Now 100% Unconditionally Discharged
- **Teardrop `.second` outlet disks (`D_o`):** Given any multi-kink model (`k : ℕ`, `σ : Fin k → Bool`) inside an open `U`, `l4BodyPush_exists_multiKink_towerStage_with_outletDisks` glues the convex-profile local resolution neck (`l4BodyPush_convexAbs`) with the symmetric slit compactification (`l4BodyPush_symSlitCompactification`), smooths the star-shaped teardrop boundary and inward collar (`l4BodyPush_starShapedDisk_with_collar`), builds an exact joint torus thickening `(s_tor, w₂_raw)` with positive first-column real part and positive determinant (nullhomotopic normal frame loop via `l4BodyPush_nullhomotopic_pos_col1_det`), and produces embedded framed `.second` outlet disks `D_o` disjoint from the stage support and pairwise disjoint on open disks.
- **Rerooted 3-level outlet charts & Stage-3 twist invariance:** `l4BodyPush_exists_pairwiseDisjoint_rerootedThreeLevel_with_outletDisks` delivers `W k : SwarmActualRerootedThreeLevelWithOutlets_ST N₀ N_sep k` in pairwise-disjoint open rooms `U_base k`, and `l4BodyPush_twist_preserves_outletDisks` keeps `D_o`, `tower`, `L`, `collar.collarMap`, and `l4CrossBaseCarrier` fixed under any Stage-3 `.second` normal-gauge twist.
- **Automatic orientation alignment & normal-block invertibility:** `l4BodyPush_normalBlock_det_ne_zero_of_coreMatch` + `l4BodyPush_flipV_preserves_kinkAdj_col0` eliminate both `det A ≠ 0` and `0 < det A` from the raw-cap interface without changing the kink-adjusted first normal column `A_adj (e₀)` or requiring a fixed choice of collar inverse chart.
- **Downstream single-index & embedded-cap closure:** `l4BodyPush_singleIndex_level4Only_of_rawCaps` turns any family of `SwarmL4RawBodyClearCap W.T t` (pairwise disjoint on `OpenD2`, `ε_T`-controlled with `l4CrossBaseCarrier W.T`) into a literal `SwarmRouteBLevel4Only_ST W.T Ω_int`. Whenever Stage-2 caps are embedded, `l4BodyPush_exists_singleIndex_level4Only_of_embeddedCaps` and `l4BodyPush_p1b_tower_v2_of_embeddedCaps` close Frontier #5 unconditionally.

### 6.2 Exact Remaining Geometric Seam (`SwarmL4RawBodyClearCapsSeam`) & Compatibility Bridges
For non-embedded (self-intersecting) Stage-2 caps, the sole remaining gap to literal frozen `P1BSeparatedGeometricTowerAssemblyV3_v2` (and `hP1B_v3` given Frontier #4 `P1BHeight2CoreCapSeparationV3_v2`) is `SwarmL4RawBodyClearCapsSeam`:
- Given our unconditionally constructed pairwise-disjoint rerooted 3-level charts `W k` with outlet disks `D_o` in pairwise-disjoint open rooms `U_base k`, produce (optionally Stage-3 twisted) `W_tw k` (same `l4CrossBaseCarrier`) and raw Level-4 caps `caps k t : SwarmL4RawBodyClearCap (W_tw k).T t` that are:
  1. self-transverse, triple-free, open-core disjoint from `T.Φ '' (T.tower.support ∪ T.L)` and `T.collar.collarMap '' outerCollarClosedHalf`,
  2. core-matching and regular on a collar annulus `(d₀, R₀)` around `S¹`,
  3. zero kink-adjusted boundary winding `w(D) - 2 s_D k(D) = 0` against *any* local left-inverse germ of the terminal boundary chart,
  4. pairwise open-core disjoint within each tower, `ε_T`-controlled with `l4CrossBaseCarrier`, and pairwise pre-carrier disjoint across indices `k ≠ l`.
- Direct compatibility bridges are wired to the two sibling repaired seams:
  - `l4BodyPush_p1b_tower_v2_of_finite2DObstacle : SwarmL4Finite2DObstacleSeam → P1BSeparatedGeometricTowerAssemblyV3_v2` (AGY #40)
  - `l4BodyPush_p1b_tower_v2_of_heightRaiseStructured : SwarmL4HeightRaiseStructuredSeam → P1BSeparatedGeometricTowerAssemblyV3_v2` (AGY #37)

### 6.3 Verified 4D Obstructions Respected
1. **`swarmNormalGauge` vs. `rotateNormal` (proved here):** `l4BodyPush_swarmNormalGauge_rotates_collarRadial` and `l4BodyPush_swarmNormalGauge_constI_moves_radial` show `swarmNormalGauge` rotates the radial collar direction `(e_r, e_b)` of `.second` outlets; thus Freedman-Quinn §1.3 boundary twisting changes `D`'s collar core and creates `|m|` transverse interior hits with `Σ₃`, which must be pushed off/tubed rather than keeping `D`'s core fixed.
2. **Opaque closed `Z_prot` obstruction (AGY #37 & #40):** Arbitrary opaque closed protected sets `Z_prot` are refuted (e.g., separating codimension-1 shells), so `SwarmL4RawBodyClearCapsSeam` avoids opaque `Z_prot` and bridges cleanly to `SwarmL4Finite2DObstacleSeam` and `SwarmL4HeightRaiseStructuredSeam`.
3. **Resolved-kink thimble framing:** `e(ν Δ₃) = ±1` blocks naive framing transfer via `ThimbleContract4D` (not imported).
4. **Dual-sphere meridian / ping-pong & non-embedded parallel pushoff obstructions:** `l4SingleSeal_compactDualSphere_meridian_obstruction` and `swarm_crossShell_nonEmbeddedDual_collision_obstruction` prevent naive isolated dual-sphere tubing without structured cross-tower/height-raising control, as also reflected in `OAI_SwarmTower_DualGaugeObstruction4D`.
