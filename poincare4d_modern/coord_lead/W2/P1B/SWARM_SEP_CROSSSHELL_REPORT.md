# Frontier #4 Cross-Index `r`-Shell Separation Engine Report — AGY #24 (`OAI_SwarmSep_CrossShell_*`)

**Date:** 2026-12-06  
**Lane:** AGY #24 v2 — Global Cross-Index `r`-Shell Separation Engine (`OAI_SwarmSep_CrossShell_*`)  
**Status:** **ENGINE COMPLETE, COMPILED, WARNING-FREE & INDEPENDENTLY GATED (`6,143` lines, `26.3 MB` `.olean`s, `28` `#print axioms`-verified declarations, `9/9` rooted `gate_file.sh` walks passed).** Unconditional elimination of arbitrary *immersed* cross-index crossings without a finite-batch local separation / clean dual oracle remains open (two exact formal obstructions are proved in-module; no acceptance theorem claiming unconditional closure of Frontier #4 was exported).

All four owned Lean modules compiled exclusively via single-target `zsh coord_lead/W2/P1B/build-direct.sh <file>` with **0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 custom `axiom`, and 0 anonymous `instance`**. No frozen files, no sibling `OAI_SwarmSep_*` files, no `Accept/*` files, no `sources/*` files, and no Lake configuration files were modified; no global `lake build` or `lake clean` was run.

---

## 1. Owned Deliverables, Line Counts, SHA-256 Hashes & Direct `.olean`s

| Module (`Poincare4DModern/Core/`) | Lines | SHA-256 | Direct `.olean` | Build Result |
|---|---:|---|---|---|
| `OAI_SwarmSep_CrossShell_SingleGrope4D.lean` | 892 | `ad8dc094c3d4f147668c2a774e93cee909d35d4ff950f46fc4c9ab1b6716500f` | `3.0M` (fresh, `21:56`) | Exit 0, 0 warnings |
| `OAI_SwarmSep_CrossShell_ExteriorTube4D.lean` | 1,393 | `14690f343271b36b7f579725d9075ddb5889a7dff5d1a855e6885bc91a45df5c` | `6.8M` (fresh, `23:14`) | Exit 0, 0 warnings |
| `OAI_SwarmSep_CrossShell_IterElim4D.lean` | 1,277 | `6be0f52207f3b05c63f3e2b2f88bd9ee9a537e6854bb6cbb250099dc95bda03b` | `5.5M` (fresh, `23:44`) | Exit 0, 0 warnings |
| `OAI_SwarmSep_CrossShell_GlobalSep4D.lean` | 2,581 | `d7d60f91f75213d7da04237e4449637008fe4b432c4bfd286c7ec863889935b4` | `11M` (fresh, `23:44`) | Exit 0, 0 warnings |
| **Total** | **6,143** | — | **26.3M** | **0 errors, 0 warnings, 0 `sorry`** |

Forbidden-token scan over `Poincare4DModern/Core/OAI_SwarmSep_CrossShell_*.lean` for `\bsorry\b|\badmit\b|^axiom |^unsafe |implemented_by|native_decide|^instance |^local instance |^scoped instance `: **0 matches (`CLEAN_NO_FORBIDDEN_TOKENS`)**.

---

## 2. Verified Architecture & Theorems by Module

### 2.1 `OAI_SwarmSep_CrossShell_SingleGrope4D.lean` (892 lines)
Defines the minimal single-grope balanced-cap input structure and unconditional per-grope / radial-shell infrastructure:
- `SwarmSepSingleGropeBalancedCaps Q k` (and `mkOfOpenBody`): minimal per-grope input requiring balanced (`discSelfInterSignSum P.orient = 0`), self-transverse (`cap_sign`), finite (`cap_finite`), triple-free (`cap_no_triple`), within-grope pairwise core-disjoint (`within_core_pair`), body-clear (`cap_open_body`, `cap_foreign_body`), dual-clear (`cap_dual`), exterior-obstacle-clear (`cap_open_ext`) top caps living inside `N₀ k` (`gropeHeightRaisingRadius δ_out`-controlled).
- `crossShellExtCoreBody`, `isCompact_crossShellExtCoreBody`, and exact clearance lemmas against root attaching seams, `OG.obstacleWExt`, duals, and foreign bodies.
- `SwarmSepSingleGropeBalancedCaps.exists_withinSeparatedFrames`: upgrades within-grope core disjointness to full-frame disjointness preserving `discCoreMap4D`, signs, and `discSelfInterSignSum = 0`.
- `SwarmSepSingleGropeBalancedCaps.exists_standardizedExtCollars`: simultaneously standardizes the exterior collar of every top cap `i : Height2CapIndex (G_W k)` via `OAI_SwarmSep_ExteriorCollar4D.exists_cap_standardized_extCollar_ST` inside pairwise-disjoint open collar rooms, preserving within-grope full-frame disjointness, `N₀ k` containment, all body/dual/obstacle clearances, double points, signs, and `discSelfInterSignSum = 0`.
- `swarm_crossShell_compactInteriorPackets`: direct compact interior truncation for arbitrary `∀ k, SwarmSepSingleGropeBalancedCaps Q k`.
- `swarm_crossShell_oddRoundOneOpen_fullClear`: pairwise-disjoint Round-1 open rooms `V' q := V q \ R_odd q` avoiding `OG.obstacleWExt`, all bodies, all duals, closed `Z₀`, and all full frames (including outer collars) of every other odd shell `q' ≠ q`.
- `swarm_crossShell_v3BalancedCoreCaps_v2_of_adjacentClear`: unconditional global assembly into `Nonempty (V3BalancedCoreCaps_v2 Q (sepEnlargedNhd OG N₀ G_W))` whenever adjacent shells (`|shell k - shell l| ≤ 1`) are core-clear.
- `swarm_crossShell_nativePush_obstructed_on_singleGrope`: formal corollary of `OAI_SwarmSep_NormalExit4D` showing native normal exits across `‖u‖ = 1` with `‖v‖ ≤ 1` hit `(G_W l).bodyCarrier` and cannot stay inside `sepSurgeryOpen Q k`.

### 2.2 `OAI_SwarmSep_CrossShell_ExteriorTube4D.lean` (1,393 lines)
Builds balanced exterior crossing elimination and unconditional diffeomorphism-push balance preservation directly on `OAI_SwarmSep_ExteriorSphere4D`, `OAI_SwarmSep_AsymTools4D`, and `OAI_SwarmSep_FinitePush4D`:
- `orderedDPSet4D_sum_even`: proves `2 ∣ ∑ p, manifoldTransverseSign4D orient f f p.1 p.2` via the fixed-point-free sign-preserving swap involution.
- `discSelfInterSignSum_eq_add_of_equiv_sum`: exact additivity of `discSelfInterSignSum` under any sign-preserving disjoint-sum equivalence `orderedDPSet4D D₁ ⊕ orderedDPSet4D D₂ ≃ orderedDPSet4D D'`.
- `swarm_crossShell_exterior_eliminate_crossing_balanced_radius_ST` (and wrapper `swarm_crossShell_exterior_eliminate_crossing_balanced_ST`): upgrades `disc_tube_along_guiding_arc_into_cap_4d` to a full balanced `SmoothCap4D b_D` surgery theorem enforcing:
  - open room confinement `D_out.open ⊆ U_room` and tight tube range localization `range D_out ⊆ range D ∪ range D_contr ∪ range D_merid ∪ ((range F.framing ∪ V_seam) ∩ (U_room \ C_avoid))`;
  - exact outer collar agreement `R_col ≤ ‖p.1‖ → D_out p = D p`;
  - self-transversality (`cap_sign`), finiteness (`cap_finite`), triple-freeness (`cap_no_triple`), and **exact balance invariance** `discSelfInterSignSum orient D_out.disc = discSelfInterSignSum orient D.disc`;
  - elimination of crossing `(y_D, x_start)` against `F`;
  - bounded modification radius `0 < ρ₀ ≤ ρ_max` preserving core values, local core-map germs `discCoreMap4D D_out =ᶠ[𝓝 x.1] discCoreMap4D D`, and simplicity on all remaining crossings `‖x.1 - y_D‖ > ρ₀`.
- `swarm_crossShell_mapDiffeoRel_preserves_invariants`: proves via `frameOrientSignAt4D_const` that for **every** `SmoothDiffeo4D M` `Φ` (no orientation hypothesis required), `C.mapDiffeoRel Φ` scales `discSelfInterSignSum` by a constant sign `ε₀ ∈ {1, -1}`, hence always preserves `discSelfInterSignSum = 0`.
- `swarm_crossShell_finiteCorePush_preserves_balance`: upgrades `exists_finite_coreSeparatedCaps` to preserve `cap_sign`, `cap_finite`, `cap_no_triple`, and `discSelfInterSignSum = 0` across any finite triple-free balanced batch in an open room `N`.

### 2.3 `OAI_SwarmSep_CrossShell_IterElim4D.lean` (1,277 lines)
Connects `OAI_SwarmSep_ExteriorTorus4D`, `OAI_SwarmSep_AsymBalance4D`, and `ExteriorTube4D`:
- `swarm_crossShell_v3_selfDisjoint_dualContraction_ST`: given a collar-standardized dual pair `(D_self, D_dual)` on handle `(i.1, h)` of `G_W k` with disjoint full frames, produces `(b_merid, _P₂, D_merid, D_contr, V_seam)` strictly inside `U_amb \ (AllBodies ∪ Z_avoid)` with:
  - `D_contr` **balanced (`discSelfInterSignSum = 0`)**, self-transverse, finite, triple-free, and **strictly disjoint from `range D_self.disc.core`** (contracting inside `V_P2 \ range D_self.disc.core`);
  - `D_merid` globally injective, meeting `D_self.disc.core` uniquely and transversely at `(u_hit, 0)` with `|sign| = 1`, and avoiding `range D_self.disc.core` on its full outer collar `{2/3 ≤ ‖p.1‖}` (via two passes of `crossShell_thinNormal_avoid_closed_annulus`);
  - open seam neighborhood `V_seam` containing `range b_merid.map` inside `U_amb \ (AllBodies ∪ Z_avoid ∪ range D_self.disc.core)`.
- `swarm_crossShell_v3_eliminate_single_crossing_balanced_ST`: unconditionally eliminates any simple transverse cross-grope crossing `(y_D, x_start)` between a balanced cap `D : SmoothCap4D b_D` (avoiding `range D_dual.disc.framing` and the torus handle) and `D_self` of `G_W k`, with exact `U_amb`-locality `range D_out ⊆ range D ∪ ((U_amb \ AllBodies) \ C_avoid)` even when `D` is a neighbor cap extending outside `U_amb`, preserving `cap_sign`, `cap_finite`, `cap_no_triple`, exact `discSelfInterSignSum`, outer collar agreement, remaining-crossing local germs, and strict crossing cardinality drop `hFin'.toFinset.card < hCrossD_fin.toFinset.card`.
- `CrossShellCleanDualOracle` & `swarm_crossShell_eliminate_all_crossings_balanced_ST`: strong induction on the finite crossing count `N = card {x | D.disc.core x ∈ range F.disc.core}` eliminating **all `N` transverse crossings** between `D` and `F` inside `U_room`, yielding `Disjoint (range D_sep.disc.core) (range F.disc.core)` while preserving `U_room`, `C_avoid`, exact outer collar agreement, `cap_sign`, `cap_finite`, `cap_no_triple`, and exact `discSelfInterSignSum`.
- `swarm_crossShell_nonEmbeddedDual_collision_obstruction`: self-contained theorem via `disc_parallelOffset_signs` showing that if `(B.cap i)` has a transverse self-double-point, every sufficiently small normal pushoff `discOffsetCore4D (B.cap i).disc w` (`‖w‖ < ε`) intersects `range (B.cap i).disc.core`.

### 2.4 `OAI_SwarmSep_CrossShell_GlobalSep4D.lean` (2,581 lines)
Complete global `r`-shell separation schedulers turning `B : ∀ k, SwarmSepSingleGropeBalancedCaps Q k` into literal `Nonempty (V3BalancedCoreCaps_v2 Q (sepEnlargedNhd OG N₀ G_W))` (all 17 fields, including `N_sep_sup`, `N_sep_disj`, `N_sep_outer`, `N_sep_other`, `N_sep_small`, `N_sep_lf`, `coreBoundary_pair`, and `cap_balance`):
- `swarm_crossShell_thinProper_preserves_balance`: wraps `ProperThin4D.SmoothCap4D.sep_thinProperIntoOpen` preserving `cap_sign`, `cap_finite`, `cap_no_triple`, `discSelfInterSignSum`, and a fixed outer collar.
- `swarm_crossShell_openRoom_evenWindow_balancedPush`: applies `swarm_crossShell_finiteCorePush_preserves_balance` to any finite `sepEvenRoundLabels OG q` window of jointly triple-free single-grope balanced caps inside an open room `N`.
- `CrossShellEvenOnlyCoreSepHyp` → `crossShellEvenOnly_of_coreLevel` → `CrossShellEvenOnlyBalancedSepHyp` → `swarm_crossShell_v3BalancedCoreCaps_v2_of_singleGrope_evenOnly` (and `_coreLevel`): **two-round truly parallel `r`-shell scheduler** operating directly on `B : ∀ k, SwarmSepSingleGropeBalancedCaps Q k`, with automatic exterior collar standardization (`exists_standardizedExtCollars`) preserved across `PartitionThin4D.sepV3_thinEvenOdd_of_coreClear` into Round 1 via `crossShell_shrink_collar_width`.
- `CrossShellThreePassBalancedSepHyp` → `swarm_crossShell_v3BalancedCoreCaps_v2_of_singleGrope` (and full-frame upgrade `swarm_crossShell_v3BalancedCoreCaps_v2_separatedFrames`): **three-pass mod-4 global `r`-shell scheduler** (Pass 1: shells `4p`; Pass 2: shells `4p + 2`; cross-parity `sepV3_thinEvenOdd_of_coreClear` + mod-4 odd `sepFamily_thinAcrossPartition`; Pass 3: all odd shells `2q + 1` in parallel inside pairwise-disjoint `V_odd q`) allowing neighbor caps `L_minus, L_plus` to be modified strictly inside `U_amb` while preserving balance `discSelfInterSignSum = 0` everywhere.
- Top-level Frontier #4 and unchanged frozen `hP1B_v3` exports:
  - `swarm_crossShell_p1b_sep_v2_of_singleGrope`
  - `swarm_crossShell_p1b_sep_v2_of_singleGrope_coreLevel`
  - `swarm_crossShell_hP1B_v3_of_singleGrope`
  - `swarm_crossShell_hP1B_v3_of_v2Assembly` (bridging to AGY #19's hot `swarm_v2Assembly_p1b_sep_of_localBatch`)
- `CrossShellIsolatedMultiCrossings` & `swarm_crossShell_v3BalancedCoreCaps_v2_of_isolatedCrossings`: end-to-end infinite-shell assembly calling `swarm_crossShell_eliminate_all_crossings_balanced_ST` simultaneously inside pairwise-disjoint open rooms (`sepLocallyFinite_disjointOpen`) across all infinitely many `r`-shells `q : ℕ` (handling arbitrary finite crossing counts `N_d ≥ 0` and nonzero algebraic intersection numbers per pair), outputting a literal `Nonempty (V3BalancedCoreCaps_v2 Q (sepEnlargedNhd OG N₀ G_W))`.

---

## 3. Axiom & Independent Gate Verification

### 3.1 `#print axioms` (28 exported declarations)
Every `#print axioms` statement across all four files outputs strictly `[propext, Classical.choice, Quot.sound]`:
- `SingleGrope4D` (6): `SwarmSepSingleGropeBalancedCaps.exists_withinSeparatedFrames`, `SwarmSepSingleGropeBalancedCaps.exists_standardizedExtCollars`, `swarm_crossShell_compactInteriorPackets`, `swarm_crossShell_oddRoundOneOpen_fullClear`, `swarm_crossShell_v3BalancedCoreCaps_v2_of_adjacentClear`, `swarm_crossShell_nativePush_obstructed_on_singleGrope`.
- `ExteriorTube4D` (6): `orderedDPSet4D_sum_even`, `discSelfInterSignSum_eq_add_of_equiv_sum`, `swarm_crossShell_exterior_eliminate_crossing_balanced_radius_ST`, `swarm_crossShell_exterior_eliminate_crossing_balanced_ST`, `swarm_crossShell_mapDiffeoRel_preserves_invariants`, `swarm_crossShell_finiteCorePush_preserves_balance`.
- `IterElim4D` (4): `swarm_crossShell_v3_selfDisjoint_dualContraction_ST`, `swarm_crossShell_v3_eliminate_single_crossing_balanced_ST`, `swarm_crossShell_eliminate_all_crossings_balanced_ST`, `swarm_crossShell_nonEmbeddedDual_collision_obstruction`.
- `GlobalSep4D` (12): `swarm_crossShell_thinProper_preserves_balance`, `swarm_crossShell_openRoom_evenWindow_balancedPush`, `crossShellEvenOnly_of_coreLevel`, `swarm_crossShell_v3BalancedCoreCaps_v2_of_singleGrope_evenOnly`, `swarm_crossShell_v3BalancedCoreCaps_v2_of_singleGrope_coreLevel`, `swarm_crossShell_v3BalancedCoreCaps_v2_of_singleGrope`, `swarm_crossShell_v3BalancedCoreCaps_v2_separatedFrames`, `swarm_crossShell_p1b_sep_v2_of_singleGrope`, `swarm_crossShell_p1b_sep_v2_of_singleGrope_coreLevel`, `swarm_crossShell_hP1B_v3_of_v2Assembly`, `swarm_crossShell_hP1B_v3_of_singleGrope`, `swarm_crossShell_v3BalancedCoreCaps_v2_of_isolatedCrossings`.

### 3.2 Rooted `coord_lead/tools/gate_file.sh` Transitive Closure Walks (`9/9` PASS)

| Module | Root (`Poincare4DModern.Core.*`) | Visited | Axioms | `sorryAx_reached` | `unknown` | `unsafe_or_partial` | Warnings | Exit |
|---|---|---:|---|---|---|---|---:|---:|
| `SingleGrope4D` | `SwarmSepSingleGropeBalancedCaps.exists_standardizedExtCollars` | 48,199 | `[Classical.choice, propext, Quot.sound]` | `false` | `0` | `0` | `0` | `0` |
| `ExteriorTube4D` | `swarm_crossShell_exterior_eliminate_crossing_balanced_radius_ST` | 40,480 | `[propext, Quot.sound, Classical.choice]` | `false` | `0` | `0` | `0` | `0` |
| `IterElim4D` | `swarm_crossShell_v3_eliminate_single_crossing_balanced_ST` | 51,632 | `[propext, Quot.sound, Classical.choice]` | `false` | `0` | `0` | `0` | `0` |
| `IterElim4D` | `swarm_crossShell_eliminate_all_crossings_balanced_ST` | 40,492 | `[propext, Quot.sound, Classical.choice]` | `false` | `0` | `0` | `0` | `0` |
| `GlobalSep4D` | `swarm_crossShell_v3BalancedCoreCaps_v2_of_singleGrope_evenOnly` | 48,346 | `[Classical.choice, propext, Quot.sound]` | `false` | `0` | `0` | `0` | `0` |
| `GlobalSep4D` | `swarm_crossShell_v3BalancedCoreCaps_v2_of_singleGrope` | 47,384 | `[Classical.choice, propext, Quot.sound]` | `false` | `0` | `0` | `0` | `0` |
| `GlobalSep4D` | `swarm_crossShell_p1b_sep_v2_of_singleGrope` | 47,824 | `[Classical.choice, propext, Quot.sound]` | `false` | `0` | `0` | `0` | `0` |
| `GlobalSep4D` | `swarm_crossShell_v3BalancedCoreCaps_v2_of_isolatedCrossings` | 49,288 | `[Classical.choice, propext, Quot.sound]` | `false` | `0` | `0` | `0` | `0` |
| `GlobalSep4D` | `swarm_crossShell_hP1B_v3_of_singleGrope` | 81,741 | `[Classical.choice, propext, Quot.sound]` | `false` | `0` | `0` | `0` | `0` |

Note: `IterElim4D` initially showed one unused existential binder name warning (`P₂` at line 281); this was renamed to `_P₂`, both `IterElim4D` and `GlobalSep4D` were rebuilt cleanly via `build-direct.sh`, and the affected `gate_file.sh` walks were re-run against the final hashes above with **0 warnings**.

---

## 4. Honest Mathematical Assessment & Exact Remaining Gap

All global infinite-family `r`-shell scheduling, enlarged neighborhood control (`sepEnlargedNhd`), cross-parity and mod-4 normal thinning (`PartitionThin4D`), core-to-full-frame proper thinning (`ProperThin4D`), diffeomorphism-push balance preservation (`FinitePush4D`), single-grope exterior collar standardization (`ExteriorCollar4D`), self-disjoint V3 exterior dual contraction (`ExteriorTorus4D` + `AsymBalance4D`), single-crossing balanced guiding-arc elimination (`ExteriorSphere4D`), and strong-induction multi-crossing elimination are **completely proved and gated with zero `sorry`**.

The **exact remaining geometric obligation** for an unconditional closure of `P1BHeight2CoreCapSeparationV3_v2` from `∀ k, Nonempty (SwarmSepSingleGropeBalancedCaps Q k)` is discharging one of the clean finite-window local obligations (`CrossShellEvenOnlyCoreSepHyp Q`, `CrossShellThreePassBalancedSepHyp Q`, or `V2AssemblyLocalBatchSepHyp`) when the top caps are **immersed with transverse self-double-points**. Specifically, two formal obstructions in this suite explain why neither naive native pushing nor naive parallel-dual tubing closes the immersed finite-batch step directly:
1. **Native exit obstruction (`swarm_crossShell_nativePush_obstructed_on_singleGrope`):** Any preconnected normal-chart path exiting a cap boundary `‖u‖ = 1` with `‖v‖ ≤ 1` intersects `(G_W l).bodyCarrier`, so `FinitePush4D` cannot execute natively inside `sepSurgeryOpen Q k` while retaining the unthinned body boundaries.
2. **Non-embedded dual collision obstruction (`swarm_crossShell_nonEmbeddedDual_collision_obstruction`):** Whenever a dual cap `D_dual` of `SwarmSepSingleGropeBalancedCaps Q k` carries a transverse self-double-point, every sufficiently small normal pushoff `discOffsetCore4D D_dual.disc w` (`‖w‖ < ε`) intersects `range D_dual.disc.core`. Consequently, tubing a crossing cap `D` off `D_self` via `swarm_crossShell_v3_eliminate_single_crossing_balanced_ST` eliminates `D ∩ D_self` with exact balance preservation (`discSelfInterSignSum = 0`), but any contraction cap `D_contr` built from small parallel offsets of an immersed `D_dual` creates new contacts with `D_dual` (and `D ∩ D_dual` if `D` is not already dual-clear), requiring an independent dual-free contraction target (`CrossShellCleanDualOracle`) or cross-balanced multi-stage contraction avoiding all kept caps and dual spheres `Q.dual`.
