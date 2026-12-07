STATUS: PAUSED (Decision 18; target P1AStage4TorusAttachments_piece open with 4 audited gaps; 5 _A3_ core modules compiled with fresh .olean objects; Accept/A3.lean not yet written)

# W2-A3 Checkpoint Report — DET Pillar A: Stage 4 Tubing on Prepared Outputs (Helper of P1A)

Stopped cleanly per binding LEAD Decision 18 (`coord_lead/W2/INTERFACE_NOTES.md`, 2026-12-05T14:44Z) immediately after finishing and compiling the in-flight theorem `exists_unitHandle_localTorus_and_caps_A3` (`BKKPR15_16_A3_UnitHandleGrope4D.lean`) and rebuilding its downstream dependent `BKKPR15_16_A3_Height2Model4D.lean`. No new files, splits, or residuals were started after Decision 18.

---

## 1. Open Residual & Target Inventory

| Name | Exact Definition (`file:line`) | Status |
|---|---|---|
| `P1AStage4TorusAttachments_piece` (current frontier residual; A3 target since P1A 13:35Z) | `Poincare4DModern/Core/BKKPR15_16Stage4PieceV3Handoff4D.lean:29` | **OPEN** (blocked as typed by Gaps 1–4 below; Gap 1 already repaired by P1A's compiled free-band candidate) |
| `P1AStage4TorusAttachments_crossPrepared` (P1A's free-band candidate replacement, NOT yet adopted during pause) | `Poincare4DModern/Core/BKKPR15_16Stage4PieceCrossPrepared4D.lean:60` | **OPEN** (resolves Gap 1 via `Q.exists_disjoint_base_families_v3`; still blocked by Gaps 2–4 until `Q` certifies them) |
| `P1AStage4TubingAttachments_prepared` (original task prompt target) | `Poincare4DModern/Core/BKKPR15_16Stage4PreparedReduction4D.lean:378` | **RETIRED / OBSTRUCTED** (scale & collar-clearance obstructions compiled in `BKKPR15_16_A3_ScaleObstruction4D.lean`) |
| `P1AStage4TorusAttachments_v3` (intermediate V3 target) | `Poincare4DModern/Core/BKKPR15_16Stage4V3Handoff4D.lean` | **RETIRED / OBSTRUCTED** (collar-clearance necessity compiled in `BKKPR15_16_A3_V3FixedBaseObstruction4D.lean`; imported by A10) |
| `Poincare4DModern/Accept/A3.lean` | *(not created yet)* | **ABSENT** (not started per Decision 18; no partial or unproved acceptance claim left on disk) |

---

## 2. Proved & Compiled `_A3_` Modules (All 5 Have Fresh `.olean` Objects)

Verified on disk at `2026-12-05T15:05:09Z`. Every exported `#print axioms` prints **strictly `[propext, Classical.choice, Quot.sound]`**. Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `implemented_by`, zero `unsafe`, zero `opaque`, and zero anonymous `instance` declarations across all 5 files.

> **Honest hygiene note**: `BKKPR15_16_A3_EuclideanHeight2Model4D.lean:1781` contains one legacy `set_option maxHeartbeats 800000 in` (on the genus-1 model-stage lemma written before the heartbeat-splitting cleanup). The other four `_A3_` files — including the newly completed 3,873-line `BKKPR15_16_A3_UnitHandleGrope4D.lean` and 1,437-line `BKKPR15_16_A3_Height2Model4D.lean` — have **zero** `set_option maxHeartbeats` and **zero** compiler warnings. Removing line 1781 by splitting that lemma into two private helpers is a trivial cleanup task after resume.

| # | File | Lines | `.olean` | SHA-256 | Build Command & Log |
|---|---|---|---|---|---|
| 1 | `Poincare4DModern/Core/BKKPR15_16_A3_ScaleObstruction4D.lean` | 275 | FRESH | `babee9b13cf71962014f5ecc96b8f6caeedc4684ad809839778a2f2e46b9907b` | `lake build Poincare4DModern.Core.BKKPR15_16_A3_ScaleObstruction4D` (exit 0, 3677 jobs; imported by P1A's `BKKPR15_16Stage4PiecePrepared4D.lean`) |
| 2 | `Poincare4DModern/Core/BKKPR15_16_A3_V3FixedBaseObstruction4D.lean` | 118 | FRESH | `ed3afbc69335ced84bf978f3ae17e24830da6fc3237888624cdd709bdb59f959` | `lake build Poincare4DModern.Core.BKKPR15_16_A3_V3FixedBaseObstruction4D` (exit 0, 3689 jobs; imported by A10's `Attack_A10_Round2_P1A.lean`) |
| 3 | `Poincare4DModern/Core/BKKPR15_16_A3_EuclideanHeight2Model4D.lean` | 2115 | FRESH | `6c9983d6dbac2388f6c60d444685539ad7a872d5120a81794844f3e366b4ac57` | `lake build Poincare4DModern.Core.BKKPR15_16_A3_EuclideanHeight2Model4D` (exit 0; replayed in `build-UnitHandleGrope4D-final.log`) |
| 4 | `Poincare4DModern/Core/BKKPR15_16_A3_UnitHandleGrope4D.lean` | 3873 | FRESH | `0cdc49c5300626a13b4adab36b9c5cb05fe5128c8c9bb9dded89426fad6564a8` | `lake build Poincare4DModern.Core.BKKPR15_16_A3_UnitHandleGrope4D` — **exit 0, 3205 jobs, 22s, 0 warnings** (`coord_lead/W2/A3/build-UnitHandleGrope4D-final.log`) |
| 5 | `Poincare4DModern/Core/BKKPR15_16_A3_Height2Model4D.lean` | 1437 | FRESH | `4b13fc616a68a5b375f4f7fe5c20cfdc0cf070fa1c70e4679934036abbd7164d` | `lake build Poincare4DModern.Core.BKKPR15_16_A3_Height2Model4D` — **exit 0, 3215 jobs, 11s, 0 warnings** (`coord_lead/W2/A3/build-Height2Model4D-final.log`; imported by P1A's `BKKPR15_16Stage4V3FullLocal_NonVacuity4D.lean`) |

### Exact Exported Theorems & `#print axioms` Output

1. **`BKKPR15_16_A3_ScaleObstruction4D.lean`**:
   - Definitions: `stage4GropeTargetRadius_A3`, `stage4CapSepRadius_A3`, `stage4LoopFillRadius_A3`, `stage4PieceRadius_A3` (`= δ_target / 7680`).
   - Compiled theorems (all `[propext, Classical.choice, Quot.sound]`):
     - `p1aFineStage3Radius_eq_div_twelve_A3`
     - `p1aFineStage3Radius_not_le_stage4PipingBudget_A3`
     - `stage4TargetRadius_not_le_chain_A3`
     - `stage4TargetRadius_lt_etaFill_A3`
     - `etaFill_not_le_stage4TargetRadius_A3`
     - `stage4PieceRadius_le_fineStage3_A3`
     - `stage4_fixedBase_requires_collar_clearance_A3`

2. **`BKKPR15_16_A3_V3FixedBaseObstruction4D.lean`**:
   - Compiled theorems (all `[propext, Classical.choice, Quot.sound]`):
     - `stage4_torusPrepared_requires_collar_clearance_A3`
     - `stage4_v3_requires_collar_clearance_A3`
     - `stage4_v3_freshDual_hit_avoids_collars_A3`

3. **`BKKPR15_16_A3_EuclideanHeight2Model4D.lean`**:
   - Explicit Euclidean chord-inversion base map `genusOneBaseMapA3`, domain `modelBaseDomA3`, seam `genusOneSeamHomeomorphA3`, boundary `genusOneBaseBoundaryA3`, framed `A`/`B` caps inside `Metric.ball 0 2`.
   - Compiled theorems (all `[propext, Classical.choice, Quot.sound]`):
     - `exists_euclidean_framed_basisA_cap_ball_two_A3`
     - `exists_euclidean_framed_basisB_cap_radial_ball_two_A3`
     - `exists_genusOne_modelStage_radial_bound_ball_two_A3`
     - `exists_euclidean_height1_modelGrope_ball_two_A3`

4. **`BKKPR15_16_A3_UnitHandleGrope4D.lean`** (`build-UnitHandleGrope4D-final.log`, exit 0, 0 warnings):
   - `standardUnitBoundaryA3 : FramedDiskBoundary Euc4 ∅`
   - `exists_unitHandle_height1_modelGrope_A3` — `[propext, Classical.choice, Quot.sound]`: constructs a genus-1 `SmoothModelGrope4D standardUnitBoundaryA3 1` strictly inside `Set.range handleToEuc4` with `bodyCarrier \ bdry ⊆ handleToEuc4 '' {p | p.1 ∈ OpenD2}`, `capsCarrier ⊆ handleToEuc4 '' handleInterior`, and injective, pairwise-disjoint, zero-double-point smooth caps.
   - **`exists_unitHandle_localTorus_and_caps_A3`** (Section 7, completed in final block) — `[propext, Classical.choice, Quot.sound]`: produces a **single smooth regular punctured-torus chart** `torusMap : Euc4 → Euc4` on `torusOpenDom ⊇ modelPuncturedTorus4D` (`ContDiffOn ℝ ∞`, bijective `fderiv`, `InjOn torusMap modelPuncturedTorus4D`) mapping `modelPuncturedTorus4D` into `Set.range handleToEuc4`, gluing identically to `handleToEuc4` along the outer boundary `S¹ × D²` via `genusOneSeamHomeomorphA3`, with exact boundary intersection `torusMap '' modelPuncturedTorus4D ∩ {z | 1 ≤ ‖(euc4ToEuc2Prod z).1‖} = Set.range standardUnitBoundaryA3.map`, exact open seam neighborhood, and carrying injective, pairwise-disjoint smooth basis caps `CA, CB` matching `torusMap ∘ torusBasisAMap` / `torusMap ∘ torusBasisBMap` strictly inside `handleToEuc4 '' handleInterior` whose open interiors are disjoint from `torusMap '' modelPuncturedTorus4D`.
   - **Why this theorem is the exact engine for local Stage 1 + Stage 2 puncture filling**: pushing `exists_unitHandle_localTorus_and_caps_A3` forward through `F ∘ (u + δ • ·, id)` inside ANY isolated embedded puncture ball `closedBall u δ × ClosedD2 ⊆ UF` directly yields every field of `P1ATorusChartPieces_piece` at that puncture (no ambient surgery needed!), AND upgrading `CA, CB` via `upgrade_embedded_cap_to_height1_A3` yields the Stage-2 height-1 grope strictly inside `F '' (handleToEuc4 '' {p | ‖p.1 - u‖ < δ ∧ p.2 ∈ OpenD2})`!

5. **`BKKPR15_16_A3_Height2Model4D.lean`** (`build-Height2Model4D-final.log`, exit 0, 0 warnings):
   - `GlobalOpenChart4D_A3` and `upgrade_embedded_cap_to_height1_A3` — `[propext, Classical.choice, Quot.sound]`: upgrades ANY embedded `SmoothCap4D b` (`Injective C.disc.framing`) in any smooth 4-manifold `M` into a genus-1 `SmoothModelGrope4D b 1` strictly inside `Set.range C.disc.framing` with injective, pairwise-disjoint, zero-double-point smooth caps.
   - Transparent identity-normalized genus-1 root stage `genusOneModelStage_A3` (`genus = 1`, `baseMap = genusOneBaseMapA3`, `baseOpenDom = modelBaseDomA3`, `torusMap _ = id`) + `euclideanHeight2ModelGrope_A3` / `euclideanHeight2ModelGrope_A3_height2` (already imported by P1A's `BKKPR15_16Stage4V3FullLocal_NonVacuity4D.lean` to prove `v3_height2_model_meridian_nonvacuous` and `v3_height2_model_collar_nonvacuous`).
   - All 6 printed theorems strictly `[propext, Classical.choice, Quot.sound]`:
     - `upgrade_embedded_cap_to_height1_A3`
     - `euclideanHeight2ModelGrope_A3_posPos_disjoint_higher`
     - `genusOneBaseMapA3_avoids_grope_of_outside_handle`
     - `euclideanHeight2ModelGrope_A3_disjoint_chordHole`
     - `euclideanHeight2ModelGrope_A3_carrier_subset_ball_two`
     - `euclideanHeight2ModelGrope_A3_nonvacuous`

---

## 3. IN PROGRESS, NOT COMPILED

**None.** All 5 `_A3_` Lean files on disk compile cleanly with fresh `.olean` objects and zero `sorry`. No unbuilt draft files exist.

---

## 4. Statements Found False / Unprovable as Typed & Their Replacements

1. **Retired `P1AStage4TubingAttachments_prepared`**:
   - **Compiled obstructions** (`BKKPR15_16_A3_ScaleObstruction4D.lean`): (a) scale mismatch (`p1aFineStage3Radius` `= δ_target / 12` exceeds the Stage 4 piping budget, replaced by `stage4PieceRadius_A3 = δ_target / 7680` and adopted by P1A in `BKKPR15_16Stage4PiecePrepared4D.lean`); (b) fixed-base collar clearance necessity (`stage4_fixedBase_requires_collar_clearance_A3`).
2. **Retired `P1AStage4TorusAttachments_v3`**:
   - **Compiled obstruction** (`BKKPR15_16_A3_V3FixedBaseObstruction4D.lean`): `stage4_v3_requires_collar_clearance_A3` and `stage4_v3_freshDual_hit_avoids_collars_A3` (imported by A10).
3. **Current `P1AStage4TorusAttachments_piece` (`BKKPR15_16Stage4PieceV3Handoff4D.lean:29`) — Four Certification Gaps (Hostile Audit, Decision 4, published in `INTERFACE_NOTES.md` 14:37Z)**:
   - **Gap 1 — Hardcoded `Q.bandStart k` extended-band collision**: `P1AStage4TorusAttachments_piece` fixes `B k := (C k).baseFamily (δ k)`, hardcoding `preparedThinMap ρ (Q.bandStart k) = id` on `{(1 + 2 * bandStart k)/4 ≤ ‖p.1‖}` (`< 1/2`), forcing pairwise disjointness of unthinned extended bands across `k ≠ l` (compiled by P1A in `stage4_piece_requires_extended_band_pairwise_v3`).
     - *Replacement (ALREADY COMPILED by P1A)*: `Q.exists_disjoint_base_families_v3` (`BKKPR15_16Stage4PieceCrossBaseFamily4D.lean`) and `P1AStage4TorusAttachments_crossPrepared` (`BKKPR15_16Stage4PieceCrossPrepared4D.lean:60`), which pick free `a k ∈ (Q.bandStart k, 1/2)` with zero extra fields on `Q`.
   - **Gap 2 — `Q.torusPuncture k` / `Q.contraction k` missing regularity, collar clearance, and foreign-body clearance**: Neither `Q.torusPuncture k` nor `Q.contraction k` certifies bijective `fderiv` (`SmoothCap4D` / `dual_regular`), collar clearance (`Disjoint (range ...) (range (S.outerCollar l).collarMap)` — `transverse_full_collar_clear` only covers `(transverseSurface k).carrier`, excluding `(torusPuncture k).core '' OpenD2`), or foreign-body clearance. This blocks BOTH building `P1AStage4FreshDualData` (even when `κ = Unit, whitneyBad = ∅`) AND Stage-1 tubing into `(clifford l).torus \ B(q_l, ε)` (which places a parallel copy of `torusPuncture l` inside `(A k).grope.bodyCarrier`).
     - *Proposed replacement*: add to `Q` (or a selected Stage-3 certificate next to `Q`) that `Q.torusPuncture k` is a regular `SmoothCap4D (Q.b_Sigma k)` gluing smoothly with `Q.transverse_model k` along `b_Sigma k`, disjoint from all `outerCollar l` and foreign `(transverseSurface l).body.thickening ∪ Set.range (torusPuncture l).framing` (all satisfied by the genuine Clifford torus `S¹ × S¹` punctured around `q_k` in a chart).
   - **Gap 3 — `Q.transverseSurface k` caps missing foreign-body clearance**: `Q` omits `k ≠ l → Disjoint (Set.range (preparedCapFraming (transverseSurface k) j)) ((transverseSurface l).body.thickening ∪ Set.range (torusPuncture l).framing)`. Without this, Stage-1 caps built from parallel copies of `transverseSurface l`'s caps can collide with foreign Stage-1 bodies `(transverseSurface m).body`.
     - *Proposed replacement*: add that pairwise foreign-body clearance to `Q`'s transverse-surface family (standard general-position / small-cap-radius consequence when building `Q` in Stage 3 / A4).
   - **Gap 4 — `Q.CrossGeneric` missing self-transversality & Whitney triple-point-freeness**: `Q.CrossGeneric` only constrains `k ≠ l` (allowing isolated tangential self-intersections `k = l, x ≠ y` and triple intersections `W_k(x) = W_l(y) = W_m(z)` where `choosePunctures` places one puncture and `P1ATorusChartPieces_piece` attaches one genus-1 torus).
     - *Proposed replacement*: add self-transversality on `k = l, x ≠ y` and triple-point-freeness across Whitney cores to `Q.CrossGeneric` (matching BKKPR Prop. 16.2 / general position of 2-discs in 4D).

---

## 5. Mathematical Design NOT YET COMPILED (Explicitly Marked Uncompiled)

The following three modules were designed during this session and **NOT YET WRITTEN OR COMPILED** (halted before creation per Decision 18):

1. **`[NOT COMPILED]` `Poincare4DModern/Core/BKKPR15_16_A3_LocalHandleTubing4D.lean`** (immediate next file on resume):
   - **`attach_local_height2_at_puncture_A3`**: push `exists_unitHandle_localTorus_and_caps_A3` forward via `F ∘ (u + δ • ·, id)` inside any isolated embedded puncture ball `closedBall u δ × ClosedD2 ⊆ UF` (`InjOn F`), producing the exact torus piece (`torusMap`, `torusOpenDom`, `seamParam = genusOneSeamHomeomorphA3`, regularity, injectivity, seam gluing, boundary intersection, open seam) AND upgrading `CA, CB` via `upgrade_embedded_cap_to_height1_A3` into a Stage-2 height-1 grope strictly inside `F '' (handleToEuc4 '' {p | ‖p.1 - u‖ < δ ∧ p.2 ∈ OpenD2})` with injective, pairwise-disjoint, zero-double-point top caps.
   - **`exists_stage12_embedded_whitney_freeBand_A3`**: combine `attach_local_height2_at_puncture_A3` + P1A's compiled `Q.exists_disjoint_base_families_v3` (`BKKPR15_16Stage4PieceCrossBaseFamily4D.lean`) to prove unconditionally (zero extra fields on `Q`) that whenever `∀ k, Q.whitneyBad k = ∅`, there exist `a, B, δ, ρ, t, A` satisfying `Prop16_2GropePieceControl Q.toOG T A` — AND keeping `Q.transverseSurface k` completely untouched at `Q.q k` (automatically fulfilling P1C/P1A's Decision 17 §2 pre-contraction torus retention request!).
2. **`[NOT COMPILED]` `Poincare4DModern/Core/BKKPR15_16_A3_FreshDualFromTransverse4D.lean`**:
   - Under Gap 2's minimal repaired contract (`torusPuncture k` regular `SmoothCap4D`, collar-clear, foreign-body-clear, gluing smoothly with `Q.transverse_model k`), apply `symmetricContractSurfaceStage` (`BKKPR17_18SymContractSurface4D.lean`), glue with `torusPuncture k` along `Q.b_Sigma k`, straighten locally at `Q.q k = W_k.core x₀` (`Q.body_transverse`, `Q.private_hit_room`) onto `(G_W k).stage1.baseMap`, and invoke P1A's compiled `P1AStage4FreshDualData.ofGeneralProductMeridians` (`BKKPR15_16Stage4V3GeneralDual4D.lean`) + `exists_regular_sphere_manifold_transport_v3` (`BKKPR15_16Stage4V3ManifoldMeridianTransport4D.lean`).
3. **`[NOT COMPILED]` `Poincare4DModern/Core/BKKPR15_16_A3_IntersectingStage12_4D.lean`**:
   - General intersecting-Whitney Stage 1 + Stage 2 on the repaired contract (Gaps 1–4 fixed): use `attach_local_height2_at_puncture_A3` at every dummy puncture and every "kept" half of a Whitney double-point pair, tube every "tubed" puncture along a pairwise-disjoint smooth guide arc on `W_l` from the hit point to a fresh normal-offset parallel copy of `Q.transverseSurface l ∪ Q.torusPuncture l` (leaving the original `Q.transverseSurface l` untouched at `Q.q l` for Decision 17 §2 retention!), and upgrade the Stage-1 caps via `prop16_2_stage2_from_smooth_caps` (`BKKPR15_16Stage4Prop16_2Realization4D.lean`) / `upgrade_embedded_cap_to_height1_A3`.

---

## 6. Single Next Step Upon Resume (For Any Model Starting Fresh)

1. Write and compile **`Poincare4DModern/Core/BKKPR15_16_A3_LocalHandleTubing4D.lean`** importing `BKKPR15_16_A3_Height2Model4D`, `BKKPR15_16Stage4PieceCrossPrepared4D`, and `BKKPR15_16Stage4Prop16_2Realization4D`:
   - Push `exists_unitHandle_localTorus_and_caps_A3` (`BKKPR15_16_A3_UnitHandleGrope4D.lean:3610`) + `upgrade_embedded_cap_to_height1_A3` (`BKKPR15_16_A3_Height2Model4D.lean`) through the affine-scaled handle chart `F ∘ (u + δ • ·, id)` to prove `attach_local_height2_at_puncture_A3` (reusable for ALL dummy/kept punctures in general Stage 1+2!).
   - Immediately wire it with P1A's compiled `Q.nonempty_separatedBaseFamilies` (`BKKPR15_16Stage4PieceCrossPrepared4D.lean:48`) to close sphere-free Stage 1 + Stage 2 on embedded Whitney discs (`∀ k, Q.whitneyBad k = ∅`), then proceed directly to `BKKPR15_16_A3_FreshDualFromTransverse4D.lean` and coordinate with P1A/A4 on adding Gaps 2–4 to `P1APreparedStage3Output_piece` (or its Decision 17 §2 strengthened successor).
2. *(Optional 5-minute hygiene pass)*: Remove the single legacy `set_option maxHeartbeats 800000 in` at `BKKPR15_16_A3_EuclideanHeight2Model4D.lean:1781` by splitting that lemma into two private helpers, then rebuild `EuclideanHeight2Model4D`, `UnitHandleGrope4D`, and `Height2Model4D`.
