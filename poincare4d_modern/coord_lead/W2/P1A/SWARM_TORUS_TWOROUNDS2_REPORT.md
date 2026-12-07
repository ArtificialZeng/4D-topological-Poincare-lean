# Frontier #3 Two-Round Stage-2 & Non-Circular Round-2 Contraction Report — AGY #33 (`SwarmTorusTwoRoundS2_*`)

- **Target frontier**: `Poincare4DModern.Core.P1AStage4TorusAttachments_v4_canon`
- **Mission**: General (non-embedded) two-round Stage-2 multi-punctured branch surgery assembly, non-circular zero-pre-budget Round-2 contraction sphere & fresh-dual global closure, two-pass core-to-framing simultaneous normal thinning, and master integration reductions targeting `P1AStage4TorusAttachments_v4_canon`.
- **Lean toolchain**: `lean-4.35.0-darwin_aarch64`
- **Module status**: **ALL 4 MODULES BUILT CLEANLY (exit 0, 0 errors, 0 file-local warnings; 38/38 `#print axioms` strictly standard `[propext, Classical.choice, Quot.sound]`) & 12/12 ROOTED `gate_file.sh` GATES PASSED (`sorryAx_reached=false`, `unknown=0 []`, `unsafe_or_partial=0 []`).**
- **Frontier #3 overall status**: **OPEN / NOT YET UNCONDITIONALLY ACCEPTED** — the four modules below close the entire Stage-2 multi-punctured assembly, combined filling/fresh-torus extraction, two-pass core-to-framing normal thinning, ambient diffeomorphism Round-2 cap push-offs, and non-circular zero-pre-budget Round-2 contraction/fresh-dual machinery, cleanly reducing `P1AStage4TorusAttachments_v4_canon` to the explicit geometric producers documented in Section 5 below.

---

## 1. Deliverables, Hashes & Hygiene Audit

The three pre-built hot modules (`01_PuncturedAssembly`, `02A_TubeStretch`, `02_Round2Contraction`) were **NOT edited or rebuilt** (replayed directly from cache during the single-target build of `03_GeneralIntegration`, with original timestamps and hashes preserved verbatim).

| File | Lines | Bytes | SHA-256 | Build Status |
| :--- | ---: | ---: | :--- | :--- |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusTwoRoundS2_01_PuncturedAssembly.lean` | 1,631 | 100,991 | `60468d1fb5f24984a16d9139d692edbb71f898a9d352e9c5ff86b032b299532c` | Untouched |
| `.lake/build/lib/lean/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusTwoRoundS2_01_PuncturedAssembly.olean` | — | 10,212,368 | `6f17bd152b7b976dd34cdd8bfbb4c4a58921086506ade974585a952689728ed6` | Replayed (`3833/3836`, hot) |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusTwoRoundS2_02A_TubeStretch.lean` | 876 | 48,412 | `2452c6bbb9140e7715d72d1ff7be7c5bd1d886f90a9a62ffebc113d3774b1a3d` | Untouched |
| `.lake/build/lib/lean/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusTwoRoundS2_02A_TubeStretch.olean` | — | 2,118,808 | `38ec147573a21f2c08d8678098b2f4bfb385aabdbee2da5b5a8d96bdbe22829d` | Replayed (`3834/3836`, hot) |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusTwoRoundS2_02_Round2Contraction.lean` | 2,184 | 139,095 | `13e16f9056f8771626075abb21c4bad997fccb7d2fe627c23632c23bdba11f7e` | Untouched |
| `.lake/build/lib/lean/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusTwoRoundS2_02_Round2Contraction.olean` | — | 13,576,024 | `b9b2228836a0e5880458fedaf11072a4de85db8aa5a05c075c5e1a656d8445dd` | Replayed (`3835/3836`, hot) |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusTwoRoundS2_03_GeneralIntegration.lean` | 2,436 | 154,846 | `fb771214f50757ec9ef96c85d93d91f8e380fc612a483d161665d9392209a54c` | New |
| `.lake/build/lib/lean/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusTwoRoundS2_03_GeneralIntegration.olean` | — | 12,379,888 | `4bfb38803a837e1ca72fcdc90b3737f5252681122b9cf59bfc0089afe6cd87f2` | Fresh (`3836/3836`, 12.6s) |

**Total codebase delivered across `SwarmTorusTwoRoundS2_*`**: 7,127 lines of Lean 4, 38,287,088 bytes of compiled `.olean` artifacts.

### Proof & Write-Domain Hygiene
- **Single-target build**:
  ```bash
  PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" \
    lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusTwoRoundS2_03_GeneralIntegration
  ```
  Result: `Build completed successfully (3836 jobs).` (exit 0, 12.6s, 0 errors, **0 file-local warnings** across all 4 `SwarmTorusTwoRoundS2_*` modules).
- **Forbidden-token scan** (`grep -nE '\b(sorry|admit|axiom|unsafe|partial)\b|^\s*instance\b' Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusTwoRoundS2_*.lean`):
  - **0** `sorry`, **0** `admit`, **0** custom `axiom`, **0** `unsafe`, **0** `partial`, **0** `instance` declarations in code across all 4 files (the sole regex match in 7,127 lines is the docstring header line 12 of `02_Round2Contraction.lean`: ``## Main Theorems (100% Unconditional, 0 `sorry`, Standard Axioms Only)``).
- **Exclusive write-domain check**: `git diff --name-only` is completely empty (0 tracked files modified; 0 other `SwarmTorus*`, `Accept/*`, `Close*`, `sources/`, or frozen files created or touched).

---

## 2. Architecture & Exported Theorem Inventory

### 2.1 `BKKPR15_16Stage4_SwarmTorusTwoRoundS2_01_PuncturedAssembly.lean` (1,631 lines)
| Line | Declaration | Role |
| ---: | :--- | :--- |
| 67 / 72 | `swarmTwoRoundBranchSubRadius`, `swarmTwoRoundTopCapRadius` | Exact 4-step two-round chain radius ladder matching `swarmTorusTwoRoundChainBudget`. |
| 89 / 93 / 103 | `swarmTwoRound_twoRoundEta_le_topCapRadius`, `swarmTwoRound_loopFill_le_topCapRadius`, `swarmTwoRound_piece_le_topCapRadius` | Monotonicity inequalities embedding `stage4TwoRoundEta_v4 η_fill`, `stage4LoopFillRadius_A3`, and `stage4PieceRadius_A3` into `swarmTwoRoundTopCapRadius (swarmGuidePieceRadius η_fill)`. |
| 268 | `SwarmTorusStage1NeckHandoff.parTorus_finite_fiber` | Proves automatically (from `torus_small`, `P.proper_r`, `S1.B.N_lf`, and compactness of `transverseSurface l.carrier`) that only finitely many Stage-1 punctures attach to any label `l`. |
| 353 | `swarm_twoRound_stage1_combined_filled_union` | Packs ALL Stage-1 `.parallelTorus` A/B parallel subcaps (within threshold `ε`) together with ALL original transverse A/B caps (at offset `0`) into one `SwarmSelectedParSubcapFamily Qv ε` and invokes `swarm_guide_twoRound_filled_union_closed` for simultaneous `SwarmFilledPairing` on every pair plus a single **closed** `Z_fill` avoiding `Qv.Q.bodyObstacle_v4` and every `swarmLiftParTorus`. |
| 460 | `swarm_twoRound_exists_fresh_parallel_tori_below_stage1` | Extracts simultaneously for all labels `l` any prescribed finite number `n l` of pairwise-disjoint fresh `SwarmLiftedParallelTorus` bands strictly below every Stage-1 offset on `Σ_l`, disjoint from all Stage-1 parallel tori and every lifted contraction neck. |
| 570 / 656 / 685 | `SwarmTwoRoundCapBranchData`, `.build`, `.small_of_pieces` | Per-branch Stage-2 resolution supporting both `.embedded` (Engine A `swarm_guide_stage2_branch_of_embedded_cap`) and `g ≥ 1` `.punctured` (Engine B `swarm_guide_stage2_branch_of_punctured_cap`, preserving `doublePoints.Finite`), with star-union diameter certification. |
| 773 / 986 | `SwarmTwoRoundBranchResolution`, `swarm_twoRound_stage2_of_punctured_branches` | Master multi-punctured Stage-2 assembler mixing `.localFill`, `.embedded`, and arbitrary `g ≥ 1` `.punctured` branches into literal `S2 : SwarmTorusStage2BranchHandoff S1 η_branch` with exact body/open-cap envelope bounds. |
| 1471 / 1608 | `SwarmTorusStage2BranchHandoff.replaceTopCaps`, `.replaceTopCaps_bodyCarrier_eq` | Body-preserving Round-2 top-cap replacement engine keeping every Stage-1 and Stage-2 body pointwise identical. |

### 2.2 `BKKPR15_16Stage4_SwarmTorusTwoRoundS2_02A_TubeStretch.lean` (876 lines)
| Line | Declaration | Role |
| ---: | :--- | :--- |
| 63 | `exists_smooth_bump_euc2` | Explicit `C^∞` Urysohn bump `χ : Euc 2 → [0, 1]` equal to `1` on compact `P ⊆ V` and vanishing outside an open subset `B_v ⊆ K_v ⊆ V`. |
| 203 | `exists_swarmTwoRound_tubeRadialStretch4D` | Iterated global `C^∞` 4D diffeomorphism on `Euc 2 × Euc 2` preserving base coordinates, fixing outside `B_v × ball 0 R_out`, never shrinking normal norms, and stretching `{χ v = 1, r_n / R_mid < ‖u‖}` strictly past unit normal norm `1`. |
| 627 | `exists_smoothDiffeo4D_of_compact_supported` | Lifts any compactly supported `SmoothEucDiffeo 4` through a `C^∞` regular injective 4D chart to a global `SmoothDiffeo4D M`. |
| 780 | `swarmTwoRound_isCompact_subPatch_compl` | Compactness of `{q : SphereS2 | q.1 ∉ L.patch₀ '' ball 0 r}` for any `0 < r ≤ L.r_patch`. |

### 2.3 `BKKPR15_16Stage4_SwarmTorusTwoRoundS2_02_Round2Contraction.lean` (2,184 lines)
| Line | Declaration | Role |
| ---: | :--- | :--- |
| 57 / 101 | `swarmTwoRound_retainedBase_avoid_own_collar`, `swarmTwoRound_retainedBase_avoid_own_tori` | Unconditional clearance of retained handle interiors from full own outer collars and own Stage-1 tori. |
| 193 | `swarmTwoRound_retainedBase_shell_clear` | Builds an open embedding tube around any compact interior retained-base subset whose outer normal shell `(1 < ‖u‖ < 1 + τ)` sits inside `O_small` and avoids `swarmFreshExterior`, own Stage-1 tori, and Stage-2 bodies. |
| 509 / 706 | `swarmTwoRound_pushOff_single_foreign_retainedBase`, `swarmTwoRound_pushOff_all_foreign_retainedBases` | Composes finitely many disjoint-support 4D tube radial-stretch diffeomorphisms to push a locally straightened sphere off **every** foreign retained base `S1.B.swarmRetainedBase S1.ρ l` (`l ≠ k`), fixing `S1.B.swarmRetainedBase S1.ρ k` and obstacles pointwise. |
| 972 | `swarm_twoRound_freshDual_unconditional_of_disjoint_spheres` | **Zero-pre-budget fresh-dual global closure**: for ANY `S1`, `S2`, and contraction spheres `D` avoiding Stage-1 tori and Stage-2 carriers — with **no** `SwarmFreshDualPreBaseBudget`, **no** `a_fresh`/`ρ_fresh`, and **no** `U_germ` — emits `Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound G)`. |
| 2040 | `swarm_twoRound_freshDual_of_round2_capB` | Constructs Round-2 contraction spheres `D_round2` via `exists_swarmGuide_contraction_of_capB` from Round-2 smooth regular B-caps `M_B` and closes `P1AStage4FreshDualData` without any pre-base budget. |
| 2098 / 2125 / 2151 | `swarm_twoRound_torus_v4_canon_of_disjoint_spheres`, `SwarmTwoRoundStage1Stage2CapBData`, `swarm_twoRound_torus_v4_canon_of_round2_capB` | Pure-DAG, zero-circularity master reductions targeting `P1AStage4TorusAttachments_v4_canon`. |

### 2.4 `BKKPR15_16Stage4_SwarmTorusTwoRoundS2_03_GeneralIntegration.lean` (2,436 lines, NEW)
| Line | Declaration | Role |
| ---: | :--- | :--- |
| 89 / 101 | `SmoothCap4D.thinNormal_doublePoints_eq`, `SmoothCap4D.exists_thinNormal_avoids_closed` | Core-to-framing normal thinning of any `SmoothCap4D b` away from any closed set `Z` disjoint from `range b.map` and `range C.disc.core`, preserving boundary `b`, core, `doublePoints`, and range inclusion. |
| 211 / 335 | `SmoothCap4D.thinHalfCollar`, `SmoothCap4D.exists_thinHalfCollar_avoids_closed` | Conjugated normal thinning via `preparedThinMap ρ a` (`a ∈ (0, 1/2)`) thinning inside `{‖u‖ < 1/2}` while fixing the entire outer half-collar `{1/2 ≤ ‖u‖ ≤ 1}` (preserving `hMB_collar` verbatim!), core, and `doublePoints`. |
| 410 / 453 | `SmoothCap4D.mapDiffeoRel_doublePoints_eq`, `.mapDiffeoRel_collar_eq` | Proves per-cap ambient `SmoothDiffeo4D M` push-offs preserve `doublePoints` and `hMB_collar` verbatim (with companion `range_eq`, `core_range_eq`, `openCap_eq`). |
| 474 / 486 / 498 / 509 | `swarm_twoRound_isClosed_allOuterCollars`, `_foreignOuterCollars`, `_allWhitneyCores`, `swarm_twoRound_capB_collar_clear_collars_whitney` | Closed global obstacle unions and automatic clearance of ANY Round-2 B-cap's outer half-collar `{1/2 ≤ ‖u‖ ≤ 1}` from all full outer collars and all Whitney disc cores (via `capB_matches_model_collar`, `transverse_full_collar_clear`, `final_cap_whitney_clear`). |
| 536 / 600 | `swarm_twoRound_dualUnion_lf_and_closed`, `swarm_twoRound_candidate_grope_lf_and_closed` | Local finiteness and global closedness of Round-2 dual unions `⋃ k, swarmClosedTorusCarrier k ∪ range (M_B k).framing` (anchored on `Qv.Q.transverse_lf`) and candidate Stage-1/2 body + top-cap-core unions (anchored on `Qv.Q.S.whitney_lf` before framing separation). |
| 783 / 913 | `SwarmTwoRoundCoreUpdateData`, `swarm_twoRound_replaceTopCaps_and_capB_of_core_disjoint` | **Two-pass simultaneous core-to-framing normal thinning**: Pass 1 thins all `M_B k` inside `{‖u‖ < 1/2}` away from closed `collars ∪ whitneyCores ∪ stage1Tori ∪ stage2Bodies ∪ topCapCores`; Pass 2 forms closed `Z_dualAll` and thins all Stage-2 top caps `(AA', AB', BA', BB')` away from `Z_dualAll`, other own Stage-2 bodies, foreign bodies, and own/foreign collars; outputs body-preserving `S2'`, thinned `M_B'`, and Round-2 contraction spheres `D_round2` via `exists_swarmGuide_contraction_of_capB`. |
| 1497 | `SwarmTwoRoundCoreUpdateData.ofExistingTopCaps` | Direct specialization when Round-1 top caps of `S2` are already core-disjoint from `M_B`. |
| 1688 | `swarm_twoRound_replaceTopCaps_of_diffeos` | Ambient `SmoothDiffeo4D M` Round-2 cap push-off closer automatically preserving `doublePoints.Finite` and `hMB_collar`. |
| 1949 | `swarm_twoRound_combined_filled_and_fresh_tori` | Unified bundle returning threshold `ε`, combined Stage-1 + original `SwarmFilledPairing`, closed `Z_fill`, AND fresh parallel-torus allocator strictly below Stage-1 bands disjoint from Stage-1 parallel tori, lifted contraction necks, and `Z_fill`. |
| 2043 / 2078 | `swarm_twoRound_torus_v4_canon_of_punctured_resolution`, `_direct` | Zero-pre-budget master reductions of `P1AStage4TorusAttachments_v4_canon` to `S1` + mixed `.embedded`/`.punctured` `SwarmTwoRoundBranchResolution` + Round-2 **2D core-level** separation (and direct single-round variant). |
| 2150 | `swarm_twoRound_torus_v4_canon_of_stage1_filled_surgery` | **Flagship general two-round closer**: extracts `(ε, hε)` first, accepts pure unbudgeted `S1` within `ε`, supplies combined `SwarmFilledPairing` + closed `Z_fill` + fresh parallel-torus allocator below `S1`, and discharges `P1AStage4TorusAttachments_v4_canon`. |
| 2245 / 2324 | `SwarmTwoRoundEmbeddedStage1NoBudget`, `swarm_twoRound_torus_v4_canon_of_embedded_subcaps_noBudget` | Strict zero-pre-budget upgrade of AGY #18's `swarm_torus_v4_canon_of_stage1Necks_embedded` (removes `SwarmFreshDualPreBaseBudget`, `ha_fresh`, `hρ_fresh`, and `U_germ`). |
| 2357 | `swarm_twoRound_torus_v4_canon_via_guide_stage1Necks` | Direct compatibility bridge emitting literal `SwarmTorusStage1And2ClosureData` and invoking AGY #18's `swarm_torus_v4_canon_of_stage1Necks`. |

---

## 3. `#print axioms` Inventory (38/38 Strictly Standard Axioms Only)

Every single audited declaration below depends exclusively on `[propext, Classical.choice, Quot.sound]`:

- **`01_PuncturedAssembly.lean` (7/7)**:
  - `SwarmTorusStage1NeckHandoff.parTorus_finite_fiber`
  - `swarm_twoRound_stage1_combined_filled_union`
  - `swarm_twoRound_exists_fresh_parallel_tori_below_stage1`
  - `SwarmTwoRoundCapBranchData.build`
  - `SwarmTwoRoundCapBranchData.small_of_pieces`
  - `swarm_twoRound_stage2_of_punctured_branches`
  - `SwarmTorusStage2BranchHandoff.replaceTopCaps`
- **`02A_TubeStretch.lean` (4/4)**:
  - `exists_smooth_bump_euc2`
  - `exists_swarmTwoRound_tubeRadialStretch4D`
  - `exists_smoothDiffeo4D_of_compact_supported`
  - `swarmTwoRound_isCompact_subPatch_compl`
- **`02_Round2Contraction.lean` (9/9)**:
  - `swarmTwoRound_retainedBase_avoid_own_collar`
  - `swarmTwoRound_retainedBase_avoid_own_tori`
  - `swarmTwoRound_retainedBase_shell_clear`
  - `swarmTwoRound_pushOff_single_foreign_retainedBase`
  - `swarmTwoRound_pushOff_all_foreign_retainedBases`
  - `swarm_twoRound_freshDual_unconditional_of_disjoint_spheres`
  - `swarm_twoRound_freshDual_of_round2_capB`
  - `swarm_twoRound_torus_v4_canon_of_disjoint_spheres`
  - `swarm_twoRound_torus_v4_canon_of_round2_capB`
- **`03_GeneralIntegration.lean` (18/18)**:
  - `SmoothCap4D.thinNormal_doublePoints_eq`
  - `SmoothCap4D.exists_thinNormal_avoids_closed`
  - `SmoothCap4D.thinHalfCollar`
  - `SmoothCap4D.exists_thinHalfCollar_avoids_closed`
  - `SmoothCap4D.mapDiffeoRel_doublePoints_eq`
  - `swarm_twoRound_isClosed_allOuterCollars`
  - `swarm_twoRound_isClosed_allWhitneyCores`
  - `swarm_twoRound_capB_collar_clear_collars_whitney`
  - `swarm_twoRound_dualUnion_lf_and_closed`
  - `swarm_twoRound_candidate_grope_lf_and_closed`
  - `swarm_twoRound_replaceTopCaps_and_capB_of_core_disjoint`
  - `swarm_twoRound_replaceTopCaps_of_diffeos`
  - `swarm_twoRound_combined_filled_and_fresh_tori`
  - `swarm_twoRound_torus_v4_canon_of_punctured_resolution`
  - `swarm_twoRound_torus_v4_canon_of_punctured_resolution_direct`
  - `swarm_twoRound_torus_v4_canon_of_stage1_filled_surgery`
  - `swarm_twoRound_torus_v4_canon_of_embedded_subcaps_noBudget`
  - `swarm_twoRound_torus_v4_canon_via_guide_stage1Necks`

---

## 4. Rooted `coord_lead/tools/gate_file.sh` Logs (12/12 PASSED)

Executed with `GATE_SCRATCH=/tmp/gate_torus_tworounds2` and relative overlay `.lake/build/lib/lean` (logs preserved under `/tmp/gate_torus_tworounds2/*.log`):

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusTwoRoundS2_03_GeneralIntegration.lean 16:38:31Z sha256=fb771214f50757ec9ef96c85d93d91f8e380fc612a483d161665d9392209a54c
WALK root=Poincare4DModern.Core.swarm_twoRound_torus_v4_canon_of_stage1_filled_surgery visited=56248
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 16:39:07Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusTwoRoundS2_03_GeneralIntegration.lean 16:38:31Z sha256=fb771214f50757ec9ef96c85d93d91f8e380fc612a483d161665d9392209a54c
WALK root=Poincare4DModern.Core.swarm_twoRound_torus_v4_canon_of_punctured_resolution visited=55838
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 16:39:07Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusTwoRoundS2_03_GeneralIntegration.lean 16:38:31Z sha256=fb771214f50757ec9ef96c85d93d91f8e380fc612a483d161665d9392209a54c
WALK root=Poincare4DModern.Core.swarm_twoRound_torus_v4_canon_of_punctured_resolution_direct visited=55851
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 16:39:07Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusTwoRoundS2_03_GeneralIntegration.lean 16:38:31Z sha256=fb771214f50757ec9ef96c85d93d91f8e380fc612a483d161665d9392209a54c
WALK root=Poincare4DModern.Core.swarm_twoRound_torus_v4_canon_of_embedded_subcaps_noBudget visited=55707
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 16:39:07Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusTwoRoundS2_03_GeneralIntegration.lean 16:39:07Z sha256=fb771214f50757ec9ef96c85d93d91f8e380fc612a483d161665d9392209a54c
WALK root=Poincare4DModern.Core.swarm_twoRound_torus_v4_canon_via_guide_stage1Necks visited=55742
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 16:39:42Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusTwoRoundS2_03_GeneralIntegration.lean 16:39:07Z sha256=fb771214f50757ec9ef96c85d93d91f8e380fc612a483d161665d9392209a54c
WALK root=Poincare4DModern.Core.swarm_twoRound_replaceTopCaps_of_diffeos visited=54564
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 16:39:42Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusTwoRoundS2_02_Round2Contraction.lean 16:39:07Z sha256=13e16f9056f8771626075abb21c4bad997fccb7d2fe627c23632c23bdba11f7e
WALK root=Poincare4DModern.Core.swarm_twoRound_torus_v4_canon_of_round2_capB visited=54873
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 16:40:33Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusTwoRoundS2_02_Round2Contraction.lean 16:39:07Z sha256=13e16f9056f8771626075abb21c4bad997fccb7d2fe627c23632c23bdba11f7e
WALK root=Poincare4DModern.Core.swarm_twoRound_torus_v4_canon_of_disjoint_spheres visited=54089
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 16:40:32Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusTwoRoundS2_02_Round2Contraction.lean 16:39:42Z sha256=13e16f9056f8771626075abb21c4bad997fccb7d2fe627c23632c23bdba11f7e
WALK root=Poincare4DModern.Core.swarm_twoRound_freshDual_unconditional_of_disjoint_spheres visited=54044
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 16:40:58Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusTwoRoundS2_02A_TubeStretch.lean 16:39:42Z sha256=2452c6bbb9140e7715d72d1ff7be7c5bd1d886f90a9a62ffebc113d3774b1a3d
WALK root=Poincare4DModern.Core.exists_swarmTwoRound_tubeRadialStretch4D visited=34844
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 16:40:18Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusTwoRoundS2_01_PuncturedAssembly.lean 16:40:18Z sha256=60468d1fb5f24984a16d9139d692edbb71f898a9d352e9c5ff86b032b299532c
WALK root=Poincare4DModern.Core.swarm_twoRound_stage2_of_punctured_branches visited=54431
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 16:40:54Z

== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusTwoRoundS2_01_PuncturedAssembly.lean 16:40:33Z sha256=60468d1fb5f24984a16d9139d692edbb71f898a9d352e9c5ff86b032b299532c
WALK root=Poincare4DModern.Core.swarm_twoRound_stage1_combined_filled_union visited=50473
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
exit=0 16:41:02Z
```

---

## 5. Honest Residual Accounting for `P1AStage4TorusAttachments_v4_canon`

### Closed 100% Unconditionally by `SwarmTorusTwoRoundS2_*`
1. **Non-Circular Zero-Pre-Budget Round-2 Contraction & Fresh-Dual Closure (`02A` + `02`)**:
   - Eliminates the circular `SwarmFreshDualPreBaseBudget` (`a_fresh`, `ρ_fresh`, `U_germ`) dependency between Stage-1 base thinning and Round-2 contraction spheres `D_round2` (which can only be constructed after `S1` and `S2` in the general non-embedded case).
   - Automatically pushes locally straightened contraction spheres off every foreign retained base `S1.B.swarmRetainedBase S1.ρ l` (`l ≠ k`) via compactly supported 4D tube radial-stretch diffeomorphisms (`exists_swarmTwoRound_tubeRadialStretch4D`, `swarmTwoRound_pushOff_all_foreign_retainedBases`).
   - Also provides a strict zero-pre-budget upgrade (`swarm_twoRound_torus_v4_canon_of_embedded_subcaps_noBudget`) for the embedded-subcap regime.
2. **Automatic Two-Round Filling & Fresh Parallel-Torus Extraction (`01` + `03`)**:
   - Automatic finite-fiber proof per transverse label `l` (`parTorus_finite_fiber`).
   - Simultaneous combined `SwarmFilledPairing` at `stage4LoopFillRadius_A3 η_fill` for all Stage-1 parallel subcaps and original transverse caps plus a single **closed** `Z_fill` disjoint from `bodyObstacle_v4` and every `swarmLiftParTorus` (`swarm_twoRound_stage1_combined_filled_union`).
   - Simultaneous fresh parallel-torus band allocation strictly below every Stage-1 offset, disjoint from all Stage-1 parallel tori, lifted contraction necks, and `Z_fill` (`swarm_twoRound_combined_filled_and_fresh_tori`).
3. **General Multi-Punctured Stage-2 Assembly & Body-Preserving Top-Cap Replacement (`01`)**:
   - Unified `.localFill` + `.embedded` (Engine A) + `g ≥ 1` `.punctured` (Engine B, preserving `doublePoints.Finite`) assembler (`swarm_twoRound_stage2_of_punctured_branches`) at the exact 4-step chain radius budget.
   - Body-preserving `replaceTopCaps` (`replaceTopCaps_bodyCarrier_eq`).
4. **Two-Pass Locally-Finite Core-to-Framing Normal Thinning & Diffeomorphism Push-Offs (`03`)**:
   - Reduces Round-2 separation between Stage-2 top caps and Round-2 B-caps `M_B k` (as well as all foreign-body, outer-collar, Whitney-core, and closed-torus clearances) from full 4D framing disjointness down to **pure 2D core-level** disjointness (`swarm_twoRound_replaceTopCaps_and_capB_of_core_disjoint`).
   - Discharges `M_B k` outer half-collar `{1/2 ≤ ‖u‖ ≤ 1}` clearance from all outer collars and Whitney cores automatically (`swarm_twoRound_capB_collar_clear_collars_whitney`).
   - Certifies `doublePoints.Finite` and `hMB_collar` invariance under ambient `SmoothDiffeo4D M` push-offs (`swarm_twoRound_replaceTopCaps_of_diffeos`), and bridges directly into AGY #18's `swarm_torus_v4_canon_of_stage1Necks` (`swarm_twoRound_torus_v4_canon_via_guide_stage1Necks`).

### Explicit Remaining Geometric Producers (NOT Closed Here)
`P1AStage4TorusAttachments_v4_canon` is not yet unconditionally inhabited; plugging the two remaining ambient 4D geometric surgery producers into `swarm_twoRound_torus_v4_canon_of_stage1_filled_surgery` (with **no** pre-base budget and **no** Round-2 4D framing-separation work) closes Frontier #3:
1. **Obligation 1 (Stage-1 ambient neck insertion `hStage1`)**: Constructing `S1 : SwarmTorusStage1NeckHandoff Qv hLift` whose `.parallelTorus` offsets satisfy `0 < α ≤ 1/200`, `ρ ≤ α/8`, and `|8 * α| < ε(l, A/B)`.
2. **Obligation 2B geometric surgery producer (`hStage2`)**: From the supplied `S1`, combined `SwarmFilledPairing`, closed `Z_fill`, and fresh parallel-torus bands strictly below `S1`, constructing:
   - the Round-1 multi-punctured Stage-2 body resolution `R : SwarmTwoRoundBranchResolution S1 (swarmGuidePieceRadius η_fill)` (tubing/pushing away self- and cross-intersections of non-embedded parallel subcaps via controlled 4D Whitney/tubing moves in the complement of `S1`), and
   - the Round-2 **2D core-level** cap separation `SwarmTwoRoundCoreUpdateData S2_r1` (separating the Stage-2 top-cap 2D cores and the Round-2 B-cap 2D cores `M_B k` while keeping `M_B k`'s fixed outer half-collar `{1/2 ≤ ‖u‖ ≤ 1}` clear of Stage-1 tori, Stage-2 bodies, and top-cap cores; note `Z_fill` only avoids `bodyObstacle_v4` and does not automatically avoid subsequently routed Stage-1 necks or Whitney bases without ambient tubing/push-off).
