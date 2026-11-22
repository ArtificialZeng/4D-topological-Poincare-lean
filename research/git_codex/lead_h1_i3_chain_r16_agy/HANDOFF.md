# HANDOFF — `LEAD-R16-AGY-H1-I3` (`i3GeometryW R` Chain)

- **Scope**: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_h1_i3_chain_r16_agy`
- **Module prefix**: `I3A` (`namespace Poincare4D.H1.Handle.I3A`)
- **Frozen target**: `Poincare4D.H1.Handle.i3GeometryW (R : OriginalRealization U) : Prop := improvementGeometry R 2 (seqProg (stepW i3Allowed))` (`H1HandleTargetR2.lean`)
- **Completed UTC**: `2026-11-20T20:54Z` (within 100-min box `19:26Z–21:06Z`)
- **Original theorem `poincare_4d_topological`**: **INCOMPLETE**. **`i3GeometryW R`**: **REDUCED** to 5 frozen open leaves (`L1, L3b, L3c, L4, L6`), with **L2** and **L5** unconditionally proved and kernel-audited.

---

## 1. Brief Targets & Completion Summary

| Target | Status | Artifacts / Theorems / Official Receipts |
|---|---|---|
| **T1** (`LANE_STATUS.md`, `CHAIN.md`, π₁ audit) | **DONE** | `LANE_STATUS.md`, `CHAIN.md` — full statement list L1–L6 (+ L3 → L2 + L3b + L3c), `HandleSiteR2`/`InvUpTo 2`/`Inv3` feeding table, size classes, verified π₁ library audit, `HandleResultR2` counterexample analysis. |
| **T2** (`I3AStatements.lean`, `i3GeometryW_of_leaves`) | **DONE** | `I3AStatements` (`build/I3AStatements-002.json`, exit 0, 236 lines), `I3AReduction` (`build/I3AReduction-002.json`, exit 0, 292 lines: `i3GeometryW_of_leaves`, `i3GeometryR2_of_leaves`), `I3AL3Split` (`build/I3AL3Split-002.json`, exit 0, 79 lines: `embeddedTransverseDiskFamily_of_split`, `i3GeometryW_of_split_leaves`). |
| **T3** (Prove leaves, riskiest first) | **PARTIAL / STRONG PROGRESS** | **Riskiest leaf L3 reduced** unconditionally to **L3b + L3c** (`embeddedTransverseDiskFamily_of_L3b_L3c`) by **unconditionally proving L2** (`markedStripGermLeaf_holds`, `build/I3AMarkedStripGerm-001.json`, exit 0 — closing the step immediately after the ambient extension and proving `original_marked_annulus_unconditional` and `collaredDisk_unconditional`). Additionally **unconditionally proved L5** (`twoHandleInv2PreservationLeaf_holds`, `build/I3AInv2Subtract-001.json`, exit 0 — both `.attach` and `.subtract`, both `.interior` and `.mixed s`). Combined reduction: `i3GeometryW_of_remaining_leaves`, `i3GeometryR2_of_remaining_leaves`, `improveTarget_two_of_remaining_leaves` (`build/I3AProvedChain-001.json`, exit 0). |
| **Audit** (`I3AAudit`) | **DONE** | `I3AAudit` (`build/I3AAudit-001.json`, exit 0, 166 lines): `I3A exact terminal types and module ownership PASS`; `AUDIT PASS owned=309 closure=64607 axioms=[Quot.sound, Classical.choice, propext]`; zero `sorry`/`admit`/`unsafe`/`partial`; all 17 modules strictly ≤ 300 lines. |

---

## 2. All 17 Officially Built Modules (all exit 0, 0 warnings, ≤ 300 lines)

| # | Module | Lines | Official Receipt | Key Declarations |
|---|---|---|---|---|
| 1 | `I3AStatements` | 236 | `build/I3AStatements-002.json` | `RelGenerated`, `GeneratesRelPi1`, `IsI3TwoHandle`, `CollaredDisk`, `SmoothDiskFamily`, `TransverseDiskFamily`, frozen leaves L1, L2, L3, L3b, L3c, L4, L5, L6 |
| 2 | `I3AReduction` | 292 | `build/I3AReduction-002.json` | `inv3_of_generators_killed`, `generatesRelPi1_of_whiskered`, `iterProg_of_transverseDiskFamily`, `i3GeometryW_of_leaves`, `i3GeometryR2_of_leaves` |
| 3 | `I3AL3Split` | 79 | `build/I3AL3Split-002.json` | `collaredDisk_of_markedStripGerm`, `embeddedTransverseDiskFamily_of_split`, `i3GeometryW_of_split_leaves` |
| 4 | `I3ALocalParameterIFT` | 62 | `build/I3ALocalParameterIFT-001.json` | `local_parameter_recovery` (ported from `codex` WIP) |
| 5 | `I3AChartVectors` | 69 | `build/I3AChartVectors-001.json` | `smooth_forward_chart_tangent`, `smooth_reverse_chart_vector`, `reverse_forward_chart_vector` |
| 6 | `I3ALocalAmbientExtension` | 114 | `build/I3ALocalAmbientExtension-001.json` | Local smooth extension of `OriginalMarkedNormalField` |
| 7 | `I3AFiniteFieldGluing` | 110 | `build/I3AFiniteFieldGluing-001.json` | Finite partition-of-unity field gluing on `W U` |
| 8 | `I3AAmbientField` | 65 | `build/I3AAmbientField-001.json` | `original_marked_ambient_extension` |
| 9 | `I3ADoubleField` | 104 | `build/I3ADoubleField-001.json` | `capInProduct`, `capInProduct_embedding`, `capInProduct_smooth`, `capInProduct_rank`, `original_marked_product_extension` |
| 10 | `I3AFlowStrip` | 256 | `build/I3AFlowStrip-001.json` | `ProductFlowStrip`, `exists_productFlowStrip` (global compact-support ODE flow on boundaryless `P × ℝ` + uniform positive-time interior width `w₀ > 0`) |
| 11 | `I3ALocalImmersion` | 148 | `build/I3ALocalImmersion-001.json` | `local_immersion_inj_and_rank` (smooth immersions between finite-dimensional boundaryless manifolds are locally injective immersions) |
| 12 | `I3AMarkedStripGerm` | 273 | `build/I3AMarkedStripGerm-001.json` | **`markedStripGermLeaf_holds` (L2 PROVED)**, `original_marked_annulus_unconditional`, `collaredDisk_unconditional`, `embeddedTransverseDiskFamily_of_L3b_L3c`, `i3GeometryW_of_leaves_L2_proved` |
| 13 | `I3AInv2Helpers` | 286 | `build/I3AInv2Helpers-001.json` | `sideSet_locallyPathConnected`, `side_tail_locallyPathConnected`, `joinedIn_of_union_single_cell`, `compact_clopen_of_union_single_cell`, `global_core_map_fix` |
| 14 | `I3AInv2Preservation` | 295 | `build/I3AInv2Preservation-001.json` | `isPathConnected_sphere_CD`, `interiorStratum_disjoint_side`, `sideSet_disjoint_of_ne`, `inv2_attach_twoHandle` |
| 15 | `I3AInv2Subtract` | 215 | `build/I3AInv2Subtract-001.json` | `inv2_subtract_twoHandle`, **`twoHandleInv2PreservationLeaf_holds` (L5 PROVED)** |
| 16 | `I3AProvedChain` | 60 | `build/I3AProvedChain-001.json` | `i3GeometryW_of_remaining_leaves`, `i3GeometryR2_of_remaining_leaves`, `improveTarget_two_of_remaining_leaves` |
| 17 | `I3AAudit` | 166 | `build/I3AAudit-001.json` | Kernel & exact-type audit (`AUDIT PASS owned=309 closure=64607 axioms=[Quot.sound, Classical.choice, propext]`) |

---

## 3. Remaining Open Leaves (5 leaves) & Recommended Next Lanes

1. **L3b (`RelativeDiskInteriorEmbeddingLeaf R`, size L–XL — HIGHEST RISK)**:
   - Input: finite family of collared continuous disks `CollaredDisk` (now unconditionally constructed via `collaredDisk_unconditional`!).
   - Output: `SmoothDiskFamily` — smooth embeddings `D_i : ClosedDisk → W U` agreeing with the proved collar on a neighborhood of `S¹`, pairwise disjoint, contained in `band R m b`, meeting `sideSet U s_i` only on the upper semicircle.
   - Next steps: (a) smooth approximation of continuous interior maps rel boundary collar in 5-manifold `W U` (chart-by-chart convolution/mollification + bump blending into the proved smooth collar); (b) 5D Whitney immersion + general-position self-intersection & cross-intersection elimination (`2+2 < 5`).
2. **L3c (`DiskFrontierTransversalityLeaf R`, size M–L — High risk)**:
   - Input: `SmoothDiskFamily` (pairwise disjoint smooth embedded 2-disks in `band R m b` with lower boundary in `{N.c < N.ρ}` and upper boundary in `sideSet U s_i`).
   - Output: `TransverseDiskFamily` — small rel-collar smooth isotopy making `N.ρ ∘ D_i` regular at `N.c` (and on `sideSet U s_i` at `N.c`), yielding a finite count `cutCount` of closed loops + boundary-to-boundary arcs of `D_i⁻¹(frontier X)`.
   - Next steps: Sard / regular-value perturbation of the smooth embedded 2-disks inside tubular neighborhoods (or tiny level perturbation `N.c + ε` via Sard's theorem if `N.ρ` is fixed, followed by ambient isotopy back to `N.c` via the level collar flow `hcCompactLevelCollarsTarget_holds`!).
3. **L4 (`InnermostSubdiskSiteLeaf R`, size L — Medium-High risk)**:
   - Input: `TransverseDiskFamily` with `0 < D.cutCount`.
   - Output: single 2-handle site `S : HandleSiteR2 X N mode` (`IsI3TwoHandle S`), isolated open support `O ⊆ band R m b`, and for every `Res : HandleResultR2 X N mode (fun _ => S) O`, a `TransverseDiskFamily` on `Res.tail` with strictly smaller `cutCount` (handle-push / surgering away the innermost subdisk or half-disk, reducing `cutCount` by ≥ 1).
   - Next steps: 2D planar topology of a finite smooth 1-manifold in `ClosedDisk` (innermost circle → `.interior` 2-handle; innermost boundary-to-boundary arc on upper semicircle → `.mixed s` 2-handle), Schoenflies/Riemann-type smooth disk parametrization of the innermost region onto `coreDom`, and pushing the remaining disk sheets across the handle trace via `HandleResultR2`.
4. **L6 (`TwoHandleRelPi1TransportLeaf U`, size L — Medium-High risk)**:
   - Input: single `.attach`/`.subtract` 2-handle (`IsI3TwoHandle S`) with precompact open support `O`.
   - Output: `GeneratesRelPi1 R m X F → GeneratesRelPi1 R m Res.tail F'` (with whiskering or direct transport to `Res.tail` when `S.disk` stays inside the band).
   - **Verified π₁ library finding**: **No existing theorem in `union_r2` directly handles 2-handles on `HandleResultR2`**. `HighIndexCellPi1`, `ThickHighHandlePi1`, and `ActualNativeHighHandlePi1` apply ONLY to `k ≥ 3`. All building blocks DO exist in `union_r2`:
     - `.attach` (2-cell attachment): `ComplementMeridians.openCover_surjective_and_kernel` (`VanKampenKernel`) + `VanKampen.fundamentalGroup_isPushout` (`VanKampen/Based`) + `H1I2.global_core_map` (`FundamentalGroup/HomotopyEquiv`) show `π₁(X) → π₁(X ∪ D²)` is surjective (killing `[∂D²]`), and `X ∪ D² ≃ Res.tail` via `Res.retract_core`!
     - `.subtract` (dual 3-cell cocore): `VanKampen.fundamentalGroupLeftToAmbientEquivOfSimplyConnected` (`VanKampen/SimplyConnectedCover`) + `simplyConnectedSpace_sphere_of_orthogonal_rank_gt_one` (`FundamentalGroup/Sphere`, since `S² = ∂D³` is simply connected!) show `π₁(Res.tail) ≃ π₁(Res.tail ∪ D³) ≃ π₁(X)` (isomorphism on `π₁`, using `Res.retract_cocore`).
5. **L1 (`FiniteRelPi1GenLeaf R`, size M–L — Medium risk)**:
   - Input: neat closed upper tail `X` with `InvUpTo 2 m X` (`X ∩ {f ≤ level (m+1)} = ∅`? Wait: `X` contains `{f ≥ level m}` and sits inside `band R m b` relative to `sideSet`).
   - Output: finite generator family `F` with `GeneratesRelPi1 R m X F`.
   - Next steps: deform every tail path `γ` in `X ∩ {f ≤ level (m+1)}` (actually `R.exhaustion (m+1)` is compact!) using `H1I2.neat_open_piece_finite_components` + finite open cover of the compact frontier / band by chart-convex balls + Lebesgue number subdivision (straight-line segments in each convex ball form a finite 1-skeleton generating all relative path classes!).

---

## 4. Key Lead Decisions Needed

1. **Integrate ambient extension WIP**: `codex/research/git_codex/lead_h1_i3_original_marked_ambient_extension` (all 7 modules) was ported as `I3ALocalParameterIFT`..`I3ADoubleField` inside this scope so L2 (`I3AFlowStrip` + `I3ALocalImmersion` + `I3AMarkedStripGerm`) builds cleanly on integration objects alone. Lead should decide whether to integrate the original `codex` ambient-extension scope first and re-target `I3AFlowStrip`/`I3AMarkedStripGerm` onto it, or integrate the `I3A` L2 modules directly.
2. **Keep single-handle + `IsCompact (closure O)` in L5/L6 vs strengthen `HandleResultR2`**: During proof of L5 we found two concrete counterexamples on arbitrary `HandleResultR2 X N .subtract S O`: (a) non-precompact `O = univ` allows `Res.tail = [0,1] × S⁴ ⊆ [0,∞) × S⁴ = X`, violating `Inv1`; (b) `j ≥ 2` without pairwise disjointness of `cocore i` allows overlapping cocores to merge components. Restricting L5/L6 to single-handle (`Fin 1`) + `IsCompact (closure O)` (discharged in 3 lines inside `I3AReduction.lean` from `O ⊆ band R m b ⊆ R.exhaustion b`) avoids modifying frozen `H1HandleTargetR2.lean` and made L5 unconditionally provable. Lead should confirm keeping this specialization.
3. **Priority order for next round**: Dispatch **L6** (cleanest algebraic-topology win using existing `VanKampen` infrastructure) and **L1** (compact Lebesgue-number 1-skeleton) in parallel with a dedicated geometric-topology lane splitting **L3b/L3c/L4** (specifically testing Sard + level-collar isotopy for L3c and planar innermost subdisk extraction for L4 before the hardest 5D Whitney embedding L3b).
