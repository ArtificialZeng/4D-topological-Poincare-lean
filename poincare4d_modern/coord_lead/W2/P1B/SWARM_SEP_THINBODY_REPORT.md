# Frontier #4 Parallel Route B — Body-Thinning Bypass Report (`OAI_SwarmSep_ThinBody*`)

**Date:** 2026-12-06  
**Lane:** AGY #6 v3 — Independent Parallel Route B (Body-Thinning Bypass)  
**Status:** **PARTIAL / SUBSTANTIVE OBSTRUCTION BYPASS PROVED AND GATED; UNCONDITIONAL `V3BalancedCoreCaps_v2 Q_thin N_sep` STILL OPEN.**

All three owned Lean modules (`6,550` total lines, `0` `sorry`, `0` custom `axiom`, `0` warnings) compiled cleanly via `zsh coord_lead/W2/P1B/build-direct.sh` and passed independent `coord_lead/tools/gate_file.sh` transitive closure walks (`sorryAx_reached=false`, `unknown=0`, `unsafe_or_partial=0`, axioms strictly `[propext, Classical.choice, Quot.sound]`). No frozen file, no other worker's file, and no Lake configuration was edited; no global `lake build` or `lake clean` was run.

---

## 1. Owned Deliverables, Line Counts, SHA-256 Hashes & Compiled Artifacts

| File | Lines | SHA-256 | Direct `.olean` | Build Result |
|---|---:|---|---|---|
| `Poincare4DModern/Core/OAI_SwarmSep_ThinBodyModel4D.lean` | 4,051 | `f1b0a018ad91db06c8a73dd23b7e9502949bb712afa0d76d6cc934289e75b7e0` | 11 MB (fresh) | Exit 0, 0 warnings |
| `Poincare4DModern/Core/OAI_SwarmSep_ThinBodyHandoff4D.lean` | 1,931 | `6cae0d02d44638193de8d2e07845da22b2afd51b63c46c09e654e4849be84fd5` | 5.9 MB (fresh) | Exit 0, 0 warnings |
| `Poincare4DModern/Core/OAI_SwarmSep_ThinBodySep4D.lean` | 568 | `eb51d79f8a6d205635e46f78aad90d500b3dc8ec636a0e59fb329ec59144eff1` | 2.9 MB (fresh) | Exit 0, 0 warnings |
| **Total** | **6,550** | — | **19.8 MB** | **0 errors, 0 warnings, 0 sorry** |

Source scan over `Poincare4DModern/Core/OAI_SwarmSep_ThinBody*.lean` for `\bsorry\b`, `\badmit\b`, `^axiom `, `^unsafe `, `implemented_by`, and `native_decide`: **0 matches** (`CLEAN_NO_FORBIDDEN_TOKENS`).

---

## 2. Verified Theorems by Module

### 2.1 `OAI_SwarmSep_ThinBodyModel4D.lean` (4,051 lines)
Implements radial normal-fiber thinning and collar extension at the single-stage and single-cap level:
- `torusNormalScale`, `baseNormalScale4D`, `exists_punctureThinScalar`: smooth radial normal-fiber rescaling shrinking torus normal fibers from radius `1` to `ρ ∈ (0, 1]` while keeping `BoundaryS1 ∪ K_keep` identically fixed (`lam = 1`) for any compact puncture-avoiding `K_keep ⊆ ClosedD2`.
- `SmoothModelSurfaceStage4D.thinNormal`: constructs the thinned `SmoothModelSurfaceStage4D b` with exact preservation of `b`, `coreSurface`, `genus`, and `baseMap` on `K_keep`, plus exposed shell clearance (`thinNormal_exposedShell_notMem`, `thinNormal_origBasisA_disjoint`, `thinNormal_origBasisB_disjoint`, `thinNormal_linkAnn_disjoint`).
- `radExpand2D` / `radExpand4D`, `radStretch2D` / `radStretch4D`, `thinCollarModel4D`: explicit `C^∞` radial collar diffeomorphisms connecting `‖v‖ = 1` (`basis{A,B}`) to `‖v‖ = ρ` (`(S.thinNormal).basis{A,B}`) strictly inside `{ρ < ‖v‖ < 1}` for `1 < ‖u‖ < 5/4`.
- `modelLinkAnnShell4D`, `isCompact_modelLinkAnnShell4D`, `modelLinkAnnShell4D_disjoint_thinCollarModel4D`, `modelLinkingAnnulus4D_mobius_mem_shell`: proves that the entire factory linking-annulus meridional boundary `linkAnnMeridBdry` lies in the compact shell `modelLinkAnnShell4D` (`‖v‖ ≥ 5/8`), 100% disjoint from both `S.thinNormal` (for `ρ < 5/8`) and both radial collars `thinCollarModel4D ρ false/true`.
- `SmoothModelSurfaceStage4D.exists_extendByRadialCollar`: smoothly extends child stages across `thinCollarModel4D` onto `(S.thinNormal).basis{A,B} j` while preserving `torusMap`, `genus`, and exact intersection `S2_ext ∩ S_thin = range b_thin.map`.
- `CInfFramedDisc.exists_extendByRadialCollar`: smoothly extends immersed top caps across `thinCollarModel4D` onto `(S.thinNormal).basis{A,B} j`, preserving `bij_fderiv`, `cap_open_disjoint_body`, `cap_dp_open`, and `cap_finite_dp`.

### 2.2 `OAI_SwarmSep_ThinBodyHandoff4D.lean` (1,931 lines)
Lifts body thinning to full height-2 gropes and the full V3 handoff, directly neutralizing both `NormalExit4D` (on original top-cap boundaries) and `FactoryClearance4D` (on factory meridional seams):
- `SmoothModelHeight2Grope4D.exists_thinBody`: thins both `stage1` (by `ρ₁ ∈ (0, 5/8)`, fixing `BoundaryS1 ∪ K_keep`) and `stage2A`/`stage2B` (by `ρ₂ ∈ (0, 1)`), collar-extending `stage2A`/`stage2B` and `capAA`/`capAB`/`capBA`/`capBB` with separated seam neighborhoods avoiding arbitrary closed obstacles `Z_s1`, `Z_s2`, while proving:
  - every original top-cap boundary `range (height2CapBoundary G i).map` is disjoint from `G_thin.bodyCarrier`;
  - every root linking-annulus shell `G.stage1.torusMap j '' modelLinkAnnShell4D` is disjoint from `G_thin.bodyCarrier`.
- `P1BGeometricHandoffV3.exists_thinBodyHandoff`: lifts any V3 family `(G_W, Q, Cgen)` to `(G_W_thin, Q_thin)` preserving `Q_thin.dual = Q.dual`, `hGW_sub`, `hGW_int`, `hBody_pw`, `hCapBody_cross`, `hInner_GW`, and all `P1BGeometricHandoffV3` fields (`product_patch`, `hit_transverse`, `hit_sign`, `collar_inward_match`, etc.), and proves:
  1. **Original-boundary clearance:** `∀ k i, range ((Cgen k).cap i).disc.framing ⊆ sepSurgeryOpen Q_thin k` (including the entire `‖u‖ = 1, ‖v‖ ≤ 1` attaching boundary!).
  2. **Root linking-annulus shell clearance:** `∀ k j, (G_W k).stage1.torusMap j '' modelLinkAnnShell4D ⊆ sepSurgeryOpen Q_thin k`.
- `thinBody_factorySeam_subset_surgeryOpen`: for every factory copy `(b_par i, T i, D i)` from `HeightTwoTransverseCopyProperty (G_W k).toSmoothModelGrope2 N`, proves `range (b_par i).map ⊆ sepSurgeryOpen Q_thin k`, directly neutralizing `sepHeight2_factoryGuide_boundary_in_body` and `sepHeight2_no_retained_factorySeam`.
- `hP1B_v3_of_thinBody_v2`: proves that constructing `∃ N_sep, Nonempty (V3BalancedCoreCaps_v2 Q_thin N_sep)` on the thinned handoff `Q_thin` + unchanged `P1BSeparatedGeometricTowerAssemblyV3_v2` implies the **exact unchanged frozen `Poincare4DModern.Core.hP1B_v3`** (automatically constructing `H`, `W`, `inv`, `CA`, `CB`, `hrel`, `D` on `Q_thin`).

### 2.3 `OAI_SwarmSep_ThinBodySep4D.lean` (568 lines)
Wires the thinned handoff directly into the compiled separation, parallel balanced contraction, even/odd scheduling, and core-surgery assembly engines:
- `thinBody_batchedCorePush_in_surgeryOpen` & `thinBody_evenWindow_corePush_in_surgeryOpen`: executes `sepFinite_batchedCorePush` on any finite cross-grope batch (and every `sepEvenRoundLabels OG q` window) of original prepared caps `(Cgen k).cap i` strictly inside `⋃ k ∈ S, sepSurgeryOpen Q_thin k` — pairwise core-disjoint and 100% disjoint from `OG.obstacleWExt`, every `(G_W_thin l).bodyCarrier`, and every `Q_thin.dual l`.
- `thinBody_factoryParallelContractA_in_surgeryOpen`: executes `sepFinite_parallelBalancedContractA` directly inside `sepSurgeryOpen Q_thin k` on disjoint factory height-1 sub-packages with body-free attaching seams `b_par i ⊆ sepSurgeryOpen Q_thin k`, producing pairwise-disjoint, algebraically balanced (`discSelfInterSignSum = 0`), transverse, finite, triple-free contracted caps whose entire full frames lie inside `sepSurgeryOpen Q_thin k`.
- `thinBody_evenOdd_balancedAssembly`: wires `sepV3_thinEvenOdd_of_coreClear`, `sepEvenOutput_isClosed`, `sepOdd_roundOneOpen_after_evenOnly`, and `sepBalancedCaps_of_coreSurgery` on `(G_W_thin, Q_thin)` to assemble `Nonempty (V3BalancedCoreCaps_v2 Q_thin (sepEnlargedNhd OG N₀ G_W_thin))` from balanced even-round + Round-1 odd-round core surgery.
- `thinBody_thinnedBoundary_nativeExit_persists`: explicitly documents and proves the residual obstruction on the *thinned* boundary itself.

---

## 3. Axiom & Gate Verification

### 3.1 `#print axioms` (all 9 exported theorems)
Every `#print axioms` check in `OAI_SwarmSep_ThinBodyHandoff4D.lean` and `OAI_SwarmSep_ThinBodySep4D.lean` printed strictly `[propext, Classical.choice, Quot.sound]`:
- `Poincare4DModern.Core.SmoothModelHeight2Grope4D.exists_thinBody`
- `Poincare4DModern.Core.P1BGeometricHandoffV3.exists_thinBodyHandoff`
- `Poincare4DModern.Core.thinBody_factorySeam_subset_surgeryOpen`
- `Poincare4DModern.Core.hP1B_v3_of_thinBody_v2`
- `Poincare4DModern.Core.thinBody_batchedCorePush_in_surgeryOpen`
- `Poincare4DModern.Core.thinBody_evenWindow_corePush_in_surgeryOpen`
- `Poincare4DModern.Core.thinBody_factoryParallelContractA_in_surgeryOpen`
- `Poincare4DModern.Core.thinBody_evenOdd_balancedAssembly`
- `Poincare4DModern.Core.thinBody_thinnedBoundary_nativeExit_persists`

### 3.2 Independent Lead Gate (`coord_lead/tools/gate_file.sh`)

| Flagship Root | Constants Visited | Axioms | `sorryAx_reached` | `unknown` | `unsafe_or_partial` | Exit |
|---|---:|---|---|---|---|---:|
| `Core.P1BGeometricHandoffV3.exists_thinBodyHandoff` | 48,494 | `[Classical.choice, propext, Quot.sound]` | `false` | `0` | `0` | `0` |
| `Core.hP1B_v3_of_thinBody_v2` | 80,292 | `[propext, Quot.sound, Classical.choice]` | `false` | `0` | `0` | `0` |
| `Core.thinBody_evenWindow_corePush_in_surgeryOpen` | 49,992 | `[propext, Quot.sound, Classical.choice]` | `false` | `0` | `0` | `0` |
| `Core.thinBody_evenOdd_balancedAssembly` | 47,176 | `[Classical.choice, propext, Quot.sound]` | `false` | `0` | `0` | `0` |

---

## 4. Honest Mathematical Assessment & Remaining Exact Gap

Body-thinning **genuinely and unconditionally removes** both obstructions diagnosed in `OAI_SwarmSep_NormalExit4D.lean` and `OAI_SwarmSep_FactoryClearance4D.lean` **on the original unthinned boundaries and factory meridional seams**:
- Every original prepared top cap `(Cgen k).cap i` (with its full attaching boundary `‖u‖ = 1, ‖v‖ ≤ 1`) now lives inside the open set `sepSurgeryOpen Q_thin k`, enabling `thinBody_batchedCorePush_in_surgeryOpen` and `thinBody_evenWindow_corePush_in_surgeryOpen`.
- Every factory meridional seam `b_par i` now lives inside `sepSurgeryOpen Q_thin k` (`thinBody_factorySeam_subset_surgeryOpen`), enabling body-free balanced contraction (`thinBody_factoryParallelContractA_in_surgeryOpen`).

However, **unconditional `V3BalancedCoreCaps_v2 Q_thin N_sep` is NOT yet closed**, for three concrete topological reasons that body-thinning alone does not resolve:
1. **Collar Re-Intersection / Thinned-Boundary Persistence (`thinBody_thinnedBoundary_nativeExit_persists`):** While `thinBody_batchedCorePush_in_surgeryOpen` separates original caps `C_1, C_2` inside `sepSurgeryOpen Q_thin` by sliding `C_1` past `b_orig 2` (`‖v‖ = 1` on `stage2`), re-extending `C_2` radially inward across `thinCollarModel4D` (`‖v‖ ∈ [1/4, 1]`) onto the thinned boundary `b_thin 2` moves `∂C_2` inward to `‖v‖ = 1/4`, where `C_1`'s pushed finger still intersects the collar (equivalently, `G_W_thin` is itself a `SmoothModelHeight2Grope4D`, so `NormalExit4D` still applies to `height2CapBoundary (G_W_thin k) i`).
2. **Disjoint Contracted Factory Targets + `childA`/`childB` Ping-Pong:** Even with `b_par i ⊆ sepSurgeryOpen Q_thin k`, `HeightTwoTransverseCopyProperty` does not supply pairwise-disjoint cross-copy cap packages for `sepFinite_parallelBalancedContractA`, and tubing a top cap into a contracted parallel copy of `childA j` (to clear `stage2B j`) introduces intersections with `capAA`, whereas tubing down to `stage1` into `Q_thin.dual` is blocked when `Q_thin.dual` is merely immersed (`CInfFramedSphere`) rather than embedded because `V3BalancedCoreCaps_v2` requires `cap_dual` disjointness from `range (Q_thin.dual l).framing`.
3. **Algebraic Balance (`discSelfInterSignSum = 0`):** `sepFinite_batchedCorePush` preserves each original cap's `discSelfInterSignSum`, which is arbitrary on `G_W`'s input caps. Achieving `discSelfInterSignSum = 0` requires either genuine balanced contraction/tubing into balanced duals or modifying the normal framing of `stage2_thin`'s tori together with local Whitney kinks.

Consequently, no acceptance theorem claiming unconditional closure of Frontier #4 was exported. The verified modules establish the complete body-thinning infrastructure, both obstruction neutralizations, and the exact audited bridge `hP1B_v3_of_thinBody_v2` to the unchanged frozen `hP1B_v3`.
