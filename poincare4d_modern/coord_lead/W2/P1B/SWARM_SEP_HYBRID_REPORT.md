# Frontier #4 Hybrid Closure Report — AGY #22 (`OAI_SwarmSep_Hybrid_*`)

**Date:** 2026-12-07  
**Lane:** AGY #22 v4 — Hybrid `ThinBody + ExteriorCollar4D + ExteriorTorus4D + HandleBalance4D` (`OAI_SwarmSep_Hybrid_*`)  
**Status:** **HYBRID SUITE COMPLETE, COMPILED, WARNING-FREE & INDEPENDENTLY GATED (`4,288` lines, `17,841,328` B / `17.0 MiB` fresh `.olean`s, `22/22` `#print axioms`-verified declarations, `13/13` rooted `gate_file.sh` walks passed). Gap 3 (`discSelfInterSignSum = 0`) and Gap 1 exterior-collar standardization on `G_W_thin` are 100% unconditionally closed; unconditional *geometric* pairwise core separation (`coreBoundary_pair`) of arbitrary immersed Stage-2 caps on fixed height-2 bodies remains open and is honestly factored into explicit minimal geometric obligations alongside two proved formal obstructions.**

All four owned Lean modules built exclusively via single-target `zsh coord_lead/W2/P1B/build-direct.sh <file>` with **0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 custom `axiom`, and 0 anonymous `instance`**. No frozen files, no sibling `OAI_SwarmSep_*` files, no `Accept/*` files, no `sources/*` files, and no Lake configuration files were modified (`git diff --name-only` empty); no global `lake build` or `lake clean` was run. No unproved acceptance theorem claiming unconditional closure of Frontier #4 was exported.

Note on ABI preservation: `OAI_SwarmSep_Hybrid_CrossOffset4D.lean` and `OAI_SwarmSep_Hybrid_HandleCross4D.lean` (including `ParallelSheetBox4D` and `hybrid_contractHandle_crossBalanced`) were already complete, fresh, and verified on entry (and are imported directly by sibling AGY #23's gated `OAI_SwarmSep_AltBdyTwist_SingleGrope4D.olean`). Both were kept unchanged to preserve full `.olean` ABI compatibility and were independently verified with `gate_file.sh`.

---

## 1. Owned Deliverables, Line Counts, SHA-256 Hashes & Direct `.olean`s

| Module (`Poincare4DModern/Core/`) | Lines | SHA-256 | Direct `.olean` (bytes / mtime) | Fresh | Build Result |
|---|---:|---|---|---:|---|
| `OAI_SwarmSep_Hybrid_CrossOffset4D.lean` | 759 | `04898e5f396cbd55ecb479e17466026c2a2beb46d180289525493a07ac512819` | `2,312,968` B (`2.2 MiB`, `2026-12-06 22:35:54`) | Yes | Exit 0, 0 warnings |
| `OAI_SwarmSep_Hybrid_HandleCross4D.lean` | 1,966 | `ae93f1e9fc286b32f24240daa9e39201296d93e450cd535219d6e7c34c7e6ca5` | `9,441,840` B (`9.0 MiB`, `2026-12-06 23:50:43`) | Yes | Exit 0, 0 warnings |
| `OAI_SwarmSep_Hybrid_Balance4D.lean` | 834 | `7a11b29fbbeb691970c7ce668ed84026cab0275fc5574223015844318e19d156` | `3,258,656` B (`3.1 MiB`, `2026-12-07 01:09:39`) | Yes | Exit 0, 0 warnings |
| `OAI_SwarmSep_Hybrid_Assemble4D.lean` | 729 | `9e252fb4035a0e014ee966f1c343e76c087d8db074dbf4f6dd41feb5ad6a8495` | `2,827,864` B (`2.7 MiB`, `2026-12-07 01:10:21`) | Yes | Exit 0, 0 warnings |
| **Total** | **4,288** | — | **`17,841,328` B (`17.0 MiB`)** | **4/4** | **0 errors, 0 warnings, 0 `sorry`** |

Forbidden-token regex scan over `Poincare4DModern/Core/OAI_SwarmSep_Hybrid_*.lean` for `\bsorry\b|\badmit\b|^axiom |^unsafe |implemented_by|native_decide|^instance |^local instance |^scoped instance `: **0 matches (`CLEAN_NO_FORBIDDEN_TOKENS`)**.

---

## 2. Verified Architecture & Theorems by Module

### 2.1 `OAI_SwarmSep_Hybrid_CrossOffset4D.lean` (759 lines)
Foundational cross-cap parallel-offset stability, collar-disjoint radial zoom, one-sided relative genericity, and formal Gap-2 collision obstruction:
- `hybrid_parallelOffset_selfDP_collision_obstruction`: proves from `disc_parallelOffset_signs` that if an immersed cap `D` has at least one transverse self-double-point, then **every** sufficiently small normal pushoff `discOffsetCore4D D.disc w` (`‖w‖ < ε`) intersects `range D.disc.core`.
- `hybrid_exists_collar_inj_and_disj_half`: upgrades `SmoothCap4D.exists_collar_inj_half` so `C.radZoom ha` is both collar-injective on `{1/2 ≤ ‖u‖}` and disjoint there from any compact `A` avoiding `range b.map`, preserving double points, transverse signs, and `discSelfInterSignSum`.
- `hybrid_cross_parallelOffset_signs`: two-sheet parallel-offset transverse sign and triple-free stability between a fixed cap `D_self` and small normal offsets of a jointly transverse, jointly triple-free cap `C₁`.
- `hybrid_make_KA_generic_vs_self`: one-sided perturbation of `K_A` strictly inside `range K_A.disc.framing` (keeping `D_self` fixed) to be self-transverse, finite, triple-free, avoid a finite set `Z_extra` and all self-DPs of `D_self`, and be jointly transverse and jointly triple-free against `D_self`.

### 2.2 `OAI_SwarmSep_Hybrid_HandleCross4D.lean` (1,966 lines)
Cross-balanced single punctured-torus handle contraction (upgrading `OAI_SwarmSep_HandleBalance4D.contractPuncturedTorusA_balanced`, directly consumed by AGY #23's `OAI_SwarmSep_AltBdyTwist_SingleGrope4D`):
- `ParallelSheetBox4D`: clean local chart witness `e_par` inside `V_room \ range D_self.disc.core` where the contracted cap `D` consists solely of two disjoint flat sheets `(w, +c_par, 0)` and `(w, -c_par, 0)`.
- `hybrid_contractHandle_crossBalanced`: contracts handle `(S, j)` along `C_A` inside `V_amb` so that `D` is simultaneously self-transverse, finite, triple-free, **self-balanced** (`∑ ordered self-DP signs = 0`), cross-transverse, finite, jointly triple-free against `D_self`, **cross-balanced** (`∑ cross signs(D_self, D) = 0`), and equipped with `Nonempty (ParallelSheetBox4D D D_self C_A.open)`.

### 2.3 `OAI_SwarmSep_Hybrid_Balance4D.lean` (834 lines)
Bridges `ThinBodyHandoff4D` / `ThinBodySep4D`, `ExteriorCollar4D`, `ExteriorTorus4D`, `ExteriorStage24D`, `Hybrid_HandleCross4D`, and `AltBdyTwist_SingleGrope4D` (built directly on `Hybrid_HandleCross4D`):
- `SmoothModelHeight2Grope4D.withCaps` (`abbrev`): replaces the 4 Stage-2 cap families while keeping `stage1`, `stage2A`, `stage2B`, and `bodyCarrier` definitionally identical.
- **`hybrid_v3_grope_replaceCaps_balanced`** (**unconditional**): replaces every grope's Stage-2 caps in place across all `k : OG.κ` with jointly transverse, jointly finite, jointly triple-free, **algebraically balanced (`discSelfInterSignSum P.orient (D k i).disc = 0`)** smooth caps inside `altBdySingleGropeRoom Q k ⊆ interior (N₀ k) ∩ OG.obstacleWExtᶜ`, keeping `bodyCarrier` and `Q.dual` unchanged and packaging `Q_bal` and `Cgen_bal : ∀ k, V3PreparedTransverseCaps Q_bal k`.
- **`hybrid_thinBody_standardizedExtCollar_in_surgeryOpen`** (**unconditional**): applies `exists_v3_standardized_extCollar_cap` directly on any **thinned** boundary `height2CapBoundary (G_W_thin k) i`, standardizing `{1 - δ/4 ≤ ‖p.1‖}` to `extBasisModel4D` with the entire open cap and exterior collar strictly inside `sepSurgeryOpen Q_thin k` (avoiding `OG.obstacleWExt`, all `G_W_thin l` bodies, all `Q_thin.dual l`, and any closed `A_avoid` off `b_thin`), preserving all double points, signs, and `discSelfInterSignSum`.
- **`hybrid_thinBody_origCaps_balanced_in_surgeryOpen`** (**unconditional**): feeds `(G_W_bal, Q_bal, Cgen_bal)` into `exists_thinBodyHandoff`, yielding `(G_W_thin, Q_thin)` with **balanced (`discSelfInterSignSum = 0`)**, within-grope jointly transverse/finite/triple-free original-boundary caps `D_orig k i` whose **entire full frames (including `{‖u‖ = 1, ‖v‖ ≤ 1}`)** AND every root linking-annulus shell `(G_W k).stage1.torusMap j '' modelLinkAnnShell4D` lie strictly inside `sepSurgeryOpen Q_thin k`.
- **`hybrid_thinBody_allCaps_balanced_jointGeneric_ST`** (**unconditional**): balances all Stage-2 caps directly on `G_W_thin`'s thinned boundaries `height2CapBoundary (G_W_thin k) i` across all `k : OG.κ`, jointly transverse/finite/triple-free, open interiors inside `sepSurgeryOpen Q_thin k`, dual-clear, body-clear (`∀ l`), inside `interior (N₀ k)`.
- **`hybrid_thinBody_allCaps_balanced_stdExtCollar_ST`** (**unconditional**): equips every cap `(k, i)` of `hybrid_thinBody_allCaps_balanced_jointGeneric_ST` with an explicit standardized polar exterior collar `extBasisModel4D` strictly inside `sepSurgeryOpen Q_thin k`, preserving `discSelfInterSignSum = 0`, transversality, finiteness, and triple-freeness.
- **`hybrid_v3_cap_balanced_avoid_ST`** (**unconditional**): obstacle-avoiding arbitrary-step `discSelfInterSignSum = 0` balancing inside `U_amb \ Z_avoid` with **no** disjoint-dual hypothesis.

### 2.4 `OAI_SwarmSep_Hybrid_Assemble4D.lean` (729 lines)
Upgrades `ThinBodySep4D` core-push results to **balanced** (`discSelfInterSignSum = 0`) cross-grope and global infinite-family same-parity separation, wires the conditional reductions to `V3BalancedCoreCaps_v2 Q_thin N_sep`, literal `P1BHeight2CoreCapSeparationV3_v2`, and unchanged frozen `Poincare4DModern.Core.hP1B_v3`, and bundles both proved formal obstructions:
- **`hybrid_thinBody_batchedBalancedCorePush_in_surgeryOpen`** & **`hybrid_thinBody_evenWindow_balancedCorePush_in_surgeryOpen`** (**unconditional**): upgrades AGY #6's `thinBody_batchedCorePush_in_surgeryOpen` and `thinBody_evenWindow_corePush_in_surgeryOpen` to **simultaneously pairwise core-disjoint AND algebraically balanced (`discSelfInterSignSum = 0`)**, self-transverse, finite, self-triple-free caps strictly inside `⋃ k ∈ S, sepSurgeryOpen Q_thin k` (avoiding `OG.obstacleWExt`, all thinned bodies, and all duals) for every finite cross-grope batch `S` and every `sepEvenRoundLabels OG q` window.
- **`hybrid_thinBody_globalSameParity_origCaps_balancedSep`** (**unconditional, infinite family**): for either parity `par : Fin 2` (`0` = all even shells `2q`, `1` = all odd shells `2q + 1`), simultaneously separates **all infinitely many** same-parity gropes at their original boundaries `height2CapBoundary (G_W k) i` via pairwise-disjoint shell rooms `W_fib m` (`shellIdx_diff_le_one_of_inter` + `sepGropeShell_fiber_finite`), yielding globally pairwise core-disjoint, **balanced (`discSelfInterSignSum = 0`)**, self-transverse, finite, self-triple-free caps with full frames inside `sepSurgeryOpen Q_thin k`.
- **`hybrid_thinBody_singleGrope_balanced_coreSep_stage1Clear`** (**unconditional**): directly on `G_W_thin`'s thinned boundaries `b_thin`, produces balanced (`discSelfInterSignSum = 0`), pairwise core-disjoint, self-transverse, finite, triple-free caps inside `interior (N₀ k) ∩ OG.obstacleWExtᶜ`, avoiding `(G_W_thin k).stage1.thickening`, all foreign thinned bodies, and all duals.
- **`HybridWithinGropeGeomSepHyp`** & **`swarm_hybrid_singleGropeBalancedCaps_of_geomSep`**: isolates the exact remaining within-grope Stage-2 body-clear geometric core-separation step (starting from our already-balanced caps!) into `SwarmSepSingleGropeBalancedCaps`.
- **`swarm_hybrid_p1b_sep_v2_of_withinAndCrossSep`**: literal `P1BHeight2CoreCapSeparationV3_v2` from `HybridWithinGropeGeomSepHyp` + `CrossShellThreePassBalancedSepHyp`.
- **`swarm_hybrid_p1b_sep_thinBody`**: `Nonempty (V3BalancedCoreCaps_v2 Q_thin (sepEnlargedNhd OG N₀ G_W_thin))` from `HybridWithinGropeGeomSepHyp` + `CrossShellThreePassBalancedSepHyp Q_thin`.
- **`swarm_hybrid_hP1B_v3_of_thinBody_threePass`**, **`swarm_hybrid_hP1B_v3_of_thinBody_coreLevel`**, and **`swarm_hybrid_hP1B_v3_of_thinBody_isolatedCrossings`**: exact bridges feeding `hP1B_v3_of_thinBody_v2` + unchanged `P1BSeparatedGeometricTowerAssemblyV3_v2` → **exact unchanged frozen `Poincare4DModern.Core.hP1B_v3`**.
- **`hybrid_residual_obstructions_bundle`**: formal conjunction pairing `thinBody_thinnedBoundary_nativeExit_persists` (Gap 1 residual) and `hybrid_parallelOffset_selfDP_collision_obstruction` (Gap 2 residual).

---

## 3. Axiom & Independent Gate Verification

### 3.1 `#print axioms` (`22/22` exported declarations)
Every single `#print axioms` check across all four modules outputs strictly `[propext, Classical.choice, Quot.sound]`:
- `CrossOffset4D` (4): `hybrid_parallelOffset_selfDP_collision_obstruction`, `hybrid_exists_collar_inj_and_disj_half`, `hybrid_cross_parallelOffset_signs`, `hybrid_make_KA_generic_vs_self`.
- `HandleCross4D` (1): `hybrid_contractHandle_crossBalanced`.
- `Balance4D` (6): `hybrid_v3_grope_replaceCaps_balanced`, `hybrid_thinBody_standardizedExtCollar_in_surgeryOpen`, `hybrid_thinBody_origCaps_balanced_in_surgeryOpen`, `hybrid_thinBody_allCaps_balanced_jointGeneric_ST`, `hybrid_thinBody_allCaps_balanced_stdExtCollar_ST`, `hybrid_v3_cap_balanced_avoid_ST`.
- `Assemble4D` (11): `hybrid_thinBody_batchedBalancedCorePush_in_surgeryOpen`, `hybrid_thinBody_evenWindow_balancedCorePush_in_surgeryOpen`, `hybrid_thinBody_globalSameParity_origCaps_balancedSep`, `hybrid_thinBody_singleGrope_balanced_coreSep_stage1Clear`, `swarm_hybrid_singleGropeBalancedCaps_of_geomSep`, `swarm_hybrid_p1b_sep_v2_of_withinAndCrossSep`, `swarm_hybrid_p1b_sep_thinBody`, `swarm_hybrid_hP1B_v3_of_thinBody_threePass`, `swarm_hybrid_hP1B_v3_of_thinBody_coreLevel`, `swarm_hybrid_hP1B_v3_of_thinBody_isolatedCrossings`, `hybrid_residual_obstructions_bundle`.

### 3.2 Rooted `coord_lead/tools/gate_file.sh` Transitive Closure Walks (`13/13` PASS)

All walks executed against overlay `Poincare4DModern/Accept/.direct`:

| Module | Root (`Poincare4DModern.Core.*`) | Visited | Axioms | `sorryAx_reached` | `unknown` | `unsafe_or_partial` | Warnings | Exit |
|---|---|---:|---|---|---|---|---:|---:|
| `CrossOffset4D` | `hybrid_make_KA_generic_vs_self` | 45,217 | `[propext, Quot.sound, Classical.choice]` | `false` | `0` | `0` | `0` | `0` |
| `HandleCross4D` | `hybrid_contractHandle_crossBalanced` | 47,801 | `[Classical.choice, propext, Quot.sound]` | `false` | `0` | `0` | `0` | `0` |
| `Balance4D` | `hybrid_v3_grope_replaceCaps_balanced` | 53,660 | `[Classical.choice, propext, Quot.sound]` | `false` | `0` | `0` | `0` | `0` |
| `Balance4D` | `hybrid_thinBody_origCaps_balanced_in_surgeryOpen` | 53,911 | `[propext, Quot.sound, Classical.choice]` | `false` | `0` | `0` | `0` | `0` |
| `Balance4D` | `hybrid_thinBody_allCaps_balanced_stdExtCollar_ST` | 53,668 | `[Classical.choice, propext, Quot.sound]` | `false` | `0` | `0` | `0` | `0` |
| `Assemble4D` | `hybrid_thinBody_evenWindow_balancedCorePush_in_surgeryOpen` | 54,055 | `[propext, Quot.sound, Classical.choice]` | `false` | `0` | `0` | `0` | `0` |
| `Assemble4D` | `hybrid_thinBody_globalSameParity_origCaps_balancedSep` | 54,053 | `[Classical.choice, propext, Quot.sound]` | `false` | `0` | `0` | `0` | `0` |
| `Assemble4D` | `swarm_hybrid_p1b_sep_v2_of_withinAndCrossSep` | 54,103 | `[Classical.choice, propext, Quot.sound]` | `false` | `0` | `0` | `0` | `0` |
| `Assemble4D` | `swarm_hybrid_p1b_sep_thinBody` | 53,936 | `[Classical.choice, propext, Quot.sound]` | `false` | `0` | `0` | `0` | `0` |
| `Assemble4D` | `swarm_hybrid_hP1B_v3_of_thinBody_threePass` | 82,465 | `[Classical.choice, propext, Quot.sound]` | `false` | `0` | `0` | `0` | `0` |
| `Assemble4D` | `swarm_hybrid_hP1B_v3_of_thinBody_coreLevel` | 82,334 | `[Classical.choice, Quot.sound, propext]` | `false` | `0` | `0` | `0` | `0` |
| `Assemble4D` | `swarm_hybrid_hP1B_v3_of_thinBody_isolatedCrossings` | 80,766 | `[Classical.choice, propext, Quot.sound]` | `false` | `0` | `0` | `0` | `0` |
| `Assemble4D` | `hybrid_residual_obstructions_bundle` | 47,209 | `[propext, Quot.sound, Classical.choice]` | `false` | `0` | `0` | `0` | `0` |

---

## 4. Brutally Honest Gap-by-Gap Accounting (vs. `SWARM_SEP_THINBODY_REPORT.md`)

| Gap from `SWARM_SEP_THINBODY_REPORT.md` | Status | What Is Unconditionally Proved vs. Exact Remaining Obstruction |
|---|---|---|
| **Gap 3** (`discSelfInterSignSum = 0` algebraic balance without touching `Q.dual`) | **CLOSED (100% UNCONDITIONAL)** | Every Stage-2 cap `(k, i)` on **both** `(G_W, Q)` and `(G_W_thin, Q_thin)` is unconditionally balanced to `discSelfInterSignSum P.orient = 0`, self-transverse, finite, within-grope jointly triple-free, open-body-clear (`∀ l`), foreign-body-clear, dual-clear (`∀ l`), obstacle-clear, inside `interior (N₀ k)` (`hybrid_v3_grope_replaceCaps_balanced`, `hybrid_thinBody_origCaps_balanced_in_surgeryOpen`, `hybrid_thinBody_allCaps_balanced_jointGeneric_ST`, `hybrid_v3_cap_balanced_avoid_ST`). No embeddedness or disjoint-dual hypothesis is required. |
| **Gap 1** (`thinBody_thinnedBoundary_nativeExit_persists`) | **PARTIALLY RESOLVED (exterior collars + `b_orig` balanced separation closed; native push across `b_thin` strictly obstructed)** | (a) Exterior-collar standardization (`extBasisModel4D`) **does** apply unconditionally to every thinned boundary `b_thin` strictly inside `sepSurgeryOpen Q_thin k` (`hybrid_thinBody_standardizedExtCollar_in_surgeryOpen`, `hybrid_thinBody_allCaps_balanced_stdExtCollar_ST`). (b) On the **original** boundaries `b_orig`, balanced cross-grope core push-down executes unconditionally inside `sepSurgeryOpen Q_thin` on every finite batch, every `sepEvenRoundLabels` window, and globally across all infinitely many same-parity shells (`hybrid_thinBody_globalSameParity_origCaps_balancedSep`). (c) **Obstruction persists** for native normal exit across `b_thin` itself (`thinBody_thinnedBoundary_nativeExit_persists` in `hybrid_residual_obstructions_bundle`): pushing a cap across `b_thin` still hits `(G_W_thin l).bodyCarrier`, and re-extending `b_orig` caps inward across `thinCollarModel4D` re-intersects pushed fingers. |
| **Gap 2** (geometric pairwise core separation `coreBoundary_pair` without `Q_thin.dual` collision) | **OPEN FOR ARBITRARY IMMERSED CAPS (exact conditional bridge + formal obstruction proved)** | By `hybrid_parallelOffset_selfDP_collision_obstruction`, whenever a dual cap `D_dual` (or dual sphere `Q_thin.dual`) carries a transverse self-double-point, **every** sufficiently small normal pushoff `discOffsetCore4D D_dual.disc w` (`‖w‖ < ε`) intersects `range D_dual.disc.core`. Thus exterior dual tubing (`ExteriorTorus4D` + `hybrid_contractHandle_crossBalanced`) eliminates `C₁ ∩ C₂` while preserving `discSelfInterSignSum = 0` and introduces only **algebraically zero-sum** opposite-sign pairs against `D_dual`, rather than **geometric** disjointness (creating `C₂`/`D_dual` ping-pong unless `D_dual` is embedded or an independent `CrossShellCleanDualOracle` exists). Similarly, Stage-1 tubing into `Q_thin.dual` collides with `Q_thin.dual` when `Q_thin.dual` is merely immersed (violating `cap_dual`). Consequently, closing literal `P1BHeight2CoreCapSeparationV3_v2` or unconditional `V3BalancedCoreCaps_v2 Q_thin N_sep` requires discharging the pure geometric obligations `HybridWithinGropeGeomSepHyp` and `CrossShellThreePassBalancedSepHyp` (or `CrossShellEvenOnlyCoreSepHyp` / `CrossShellIsolatedMultiCrossings`), e.g. via a height-raising / non-fixed-height-2 bypass in `hP1B_v3` rather than naive parallel-offset dual tubing on fixed height-2 bodies. |
