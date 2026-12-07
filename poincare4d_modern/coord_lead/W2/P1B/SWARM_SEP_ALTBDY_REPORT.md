# Frontier #4 Single-Grope Exterior Balancing Report — AGY #23 (`OAI_SwarmSep_AltBdyTwist_*`)

**Date:** 2026-12-07  
**Lane:** AGY #23 v3 — Single-Grope Exterior Balancing Engine (`OAI_SwarmSep_AltBdyTwist_*`)  
**Status:** **UNCONDITIONAL SINGLE-GROPE ALGEBRAIC BALANCING (`discSelfInterSignSum = 0`) & LOCAL CORE-SEPARATION SUITE COMPLETE, COMPILED, WARNING-FREE & INDEPENDENTLY GATED (`7,027` lines, `34.2 MB` / `32.6 MiB` fresh `.olean`s, `16` `#print axioms`-verified declarations, `10/10` rooted `gate_file.sh` walks passed).** Simultaneous *within-grope* Stage-2 body-clearness and pairwise core disjointness (`SwarmSepSingleGropeBalancedCaps Q k`) for arbitrary *immersed* Stage-2 caps remains honestly factored into the clean conditional adapter `exists_swarmSepSingleGropeBalancedCaps_of_withinBodyClearSep_4d`.

All three owned Lean modules built exclusively via single-target `zsh coord_lead/W2/P1B/build-direct.sh <file>` with **0 errors, 0 warnings, 0 `sorry`, 0 `admit`, 0 custom `axiom`, and 0 anonymous `instance`**. No frozen files, no sibling `OAI_SwarmSep_*` files, no `Accept/*` files, no `sources/*` files, and no Lake configuration files were modified; no global `lake build` or `lake clean` was run.

---

## 1. Owned Deliverables, Line Counts, SHA-256 Hashes & Direct `.olean`s

| Module (`Poincare4DModern/Core/`) | Lines | SHA-256 | Direct `.olean` | Fresh | Build Result |
|---|---:|---|---|---:|---|
| `OAI_SwarmSep_AltBdyTwist_DiagGuide4D.lean` | 1,569 | `2fcade3c3e8044c379609469d4880e59e33e7a25de917ef7a63e5cfe3bdd82a7` | `6,998,168` B (`6.7M`, `Dec 6 22:28`) | Yes | Exit 0, 0 warnings |
| `OAI_SwarmSep_AltBdyTwist_TwistStep4D.lean` | 3,458 | `e279e2d665b248782815faf4c21a44ffc76bcdb885b0a2e3de7730c88cf0b8e9` | `16,686,752` B (`16M`, `Dec 7 00:31`) | Yes | Exit 0, 0 warnings |
| `OAI_SwarmSep_AltBdyTwist_SingleGrope4D.lean` | 2,000 | `a61f3b0f14b026e1ad6d310cba9d4f6bb53bbb65ac9a1f47a62ce9f2770cd474` | `10,513,064` B (`10M`, `Dec 7 00:36`) | Yes | Exit 0, 0 warnings |
| **Total** | **7,027** | — | **`34,197,984` B (`32.6 MiB`)** | **3/3** | **0 errors, 0 warnings, 0 `sorry`** |

Note: `OAI_SwarmSep_AltBdyTwist_TwistStep4D.lean` emits one harmless non-diagnostic stderr message from Mathlib's `linarith` (`Error in Linarith.normalizeDenominatorsLHS: Expr.rewrite may not produce subgoals.`) during tactic normalization before closing the goal cleanly with exit code `0` and `0` compiler warnings.

Forbidden-token regex scan over `Poincare4DModern/Core/OAI_SwarmSep_AltBdyTwist_*.lean` for `\bsorry\b|\badmit\b|^axiom |^unsafe |implemented_by|native_decide|^instance |^local instance |^scoped instance `: **0 matches across all 3 files**.

---

## 2. Verified Architecture & Theorems by Module

### 2.1 `OAI_SwarmSep_AltBdyTwist_DiagGuide4D.lean` (1,569 lines)
Local 2D bump-shift reparametrization, straightened transverse intersection chart, and diagonal guiding disc (`±1` target-flip selectable):
- `altBdyBoxBump2D`, `altBdyBumpShift2D`, `exists_altBdyBumpShift2D_thresh`: smooth compactly supported 2D shift diffeomorphism inside `‖u‖ < 1/2`.
- `SmoothCap4D.reparamAltBdyBumpShift` (+ `_core_eq`, `_framing_eq`, `_range_eq`, `_open_eq`, `_collar_eq`, `_injective`): reparametrizes the meridional cap near `0` while keeping its full range, open interior, and outer collar `{1/2 ≤ ‖u‖}` identical.
- `altBdyClampBall4D`, `exists_transverse_straight_chart_4d`: smooth chart straightening any transverse 4D intersection `D_self.core u_hit = D_merid.core 0` into the standard coordinate planes.
- `altBdyDiagAffine4D`, `altBdyDiagLin4D`, `exists_local_diag_guiding_disc_4d`: constructs a local embedded diagonal guiding disc `F_aux` joining `y_D = u_hit + c • e₁` on `D_self` to `0` on the bump-shifted `D_merid'` (whose unique `D_self`-hit moves to `w_hit = -c • e₁`), avoiding `K` and any closed obstacle `A_avoid` off `p_hit`, with selectable sign flip `target_flip : Bool`.

### 2.2 `OAI_SwarmSep_AltBdyTwist_TwistStep4D.lean` (3,458 lines)
Pure `SmoothCap4D` fixed-boundary **`±1` self-intersection sign-sum shift** engine allowing **arbitrary cross-balanced immersed contraction caps** `D_contr` (no embeddedness or `D_self`-disjointness required!):
- `discSelfInterSignSum_eq_add_pair_and_zeroSum_of_equiv` (and `discSelfInterSignSum_eq_add_pair_of_equiv`): proves `discSelfInterSignSum orient D' = discSelfInterSignSum orient D₁ + discSelfInterSignSum orient D₂ + δ_sgn` under a sign-preserving bijection `((orderedDPSet4D D₁ ⊕ orderedDPSet4D D₂) ⊕ Bool) ⊕ (Cross × Bool) ≃ orderedDPSet4D D'` where the cross-terms satisfy `∑ q : Cross, sc q = 0`.
- `det_fderiv_zone3b_map_sign`: exact Jacobian determinant sign for the zone-3b circle-inversion tubing map.
- `smoothCap_same_core_range_diffeo_on_simple_4d`: constant-sign diffeomorphism rigidity on the simple locus between two regular `SmoothCap4D`s sharing core image and boundary image.
- `exists_cap_insert_balanced_2kink_4d`: inserts a balanced `(+1, -1)` 2-kink pair (`OAI_A8_KinkyLayerChart4D`) inside a tiny ball around an interior simple point, keeping the boundary, outer collar, framing containment, `Z_avoid`-clearance, and `discSelfInterSignSum` unchanged while guaranteeing a transverse self-double-point.
- `exists_altBdyTwist_pm_one_crossBalanced_4d` (and `exists_altBdyTwist_pm_one_4d`): tubes `D_self` along `F_aux` into `D_merid ∪ D_contr` (using `OAI_SwarmSep_ExteriorSphere4D.disc_tube_along_guiding_arc_into_cap_4d`) strictly inside `U_room`, preserving `b_self`, outer collar agreement, `cap_sign`, `cap_finite`, `cap_no_triple`, and shifting `discSelfInterSignSum orient D_out.disc = discSelfInterSignSum orient D_self.disc + δ_sgn` for any prescribed `δ_sgn ∈ {1, -1}`.

### 2.3 `OAI_SwarmSep_AltBdyTwist_SingleGrope4D.lean` (2,000 lines)
Single-grope V3 exterior balancing pipeline (`Q.dual`-free, bypassing `NormalExit4D` & `FactoryClearance4D` via exterior collars `ExteriorCollar4D` and the exterior linking torus `ExteriorTorus4D`):
- `altBdy_contractGenus1_crossBalanced`: upgrades genus-1 contraction via `hybrid_contractHandle_crossBalanced`, `hybrid_exists_collar_inj_and_disj_half`, `SmoothCap4D.radZoom_signSum` + `orderedDPSet4D_sum_even`, and `glueCapsIntoPuncturedBase4D_exact`, yielding a contraction cap `C` with BOTH `discSelfInterSignSum orient C.disc = 0` AND exact zero cross-intersection sign sum `∑ sign(D_self, C) = 0`.
- `exists_v3_exterior_dual_crossBalanced_ST`: lifts `exists_v3_exterior_dual_contraction_ST` to construct a body-clear, dual-clear, self-balanced (`discSelfInterSignSum = 0`) AND `D_self_std`-cross-balanced exterior dual contraction `(b_merid, P₂, D_merid, D_contr)` using `hybrid_make_KA_generic_vs_self` (with NO embeddedness assumption on `D_dual`!).
- `exists_v3_stage2_altBdyTwist_pm_one_4d`: unconditionally shifts `discSelfInterSignSum P.orient D_self.disc` by any `δ_sgn ∈ {1, -1}` on any V3 Stage-2 cap `(k, i)` strictly inside `U_amb \ AllBodies` at fixed boundary `height2CapBoundary (G_W k) i`.
- `exists_v3_stage2_cap_balanced_4d`: inducts on `(discSelfInterSignSum P.orient D_self.disc).natAbs` to unconditionally achieve `discSelfInterSignSum P.orient D_bal.disc = 0` while remaining full-body-clear, foreign-body-clear, self-transverse, finite, and triple-free inside `U_amb`.
- `exists_tripleFree_transverse_balanced_capFamily_4d`: perturbs any finite family of self-transverse, finite smooth caps strictly inside each cap's own framing and `handleInterior` to a jointly transverse, jointly finite, jointly triple-free family preserving every `discSelfInterSignSum` verbatim.
- `altBdySingleGropeRoom Q k` (`⊆ interior (N₀ k) ∩ OG.obstacleWExtᶜ`, avoiding all `Q.dual l` and all foreign bodies `(G_W l).bodyCarrier`, `l ≠ k`) + `isOpen_altBdySingleGropeRoom`, `extCoreBody_subset_altBdySingleGropeRoom`, `altBdySingleGropeRoom_disjoint_obstacleW`, `altBdySingleGropeRoom_disjoint_dual`, `altBdySingleGropeRoom_disjoint_foreign_body`.
- **`exists_v3_singleGrope_allCaps_balanced_4d` (Flagship #1 — UNCONDITIONAL):** Given any fixed `k : OG.κ`, `Q : P1BGeometricHandoffV3 OG N₀ G_W`, `Cgen : V3PreparedTransverseCaps Q k`, and `Ctf : V3PreparedTripleFreeCaps Cgen` under standard V3 handoff controls, produces `D : ∀ i : Height2CapIndex (G_W k), SmoothCap4D (height2CapBoundary (G_W k) i)` inside `altBdySingleGropeRoom Q k ⊆ interior (N₀ k) ∩ OG.obstacleWExtᶜ` that is simultaneously **balanced (`∀ i, discSelfInterSignSum P.orient (D i).disc = 0`)**, **full body-clear against ALL `G_W l` (including `l = k`)**, **foreign-body-clear**, **dual-clear against ALL `Q.dual l`**, **obstacle-clear (`OG.obstacleWExtᶜ`)**, **jointly transverse**, **jointly finite**, and **jointly triple-free**!
- **`exists_v3_singleGrope_balanced_and_localCoreSeparated_4d` (Flagship #2 — UNCONDITIONAL):** Composes `exists_v3_singleGrope_allCaps_balanced_4d` with `swarm_crossShell_finiteCorePush_preserves_balance` inside `altBdySingleGropeRoom Q k \ (G_W k).stage1.toThickened.thickening`, producing `E : ∀ i, SmoothCap4D (height2CapBoundary (G_W k) i)` that is simultaneously **pairwise core-disjoint**, **balanced (`∀ i, discSelfInterSignSum P.orient (E i).disc = 0`)**, self-transverse, finite, self-triple-free, strictly inside `interior (N₀ k) ∩ OG.obstacleWExtᶜ`, and disjoint from `(G_W k).stage1.toThickened.thickening`, all foreign bodies `(G_W l).bodyCarrier` (`l ≠ k`), and all dual framings `(Q.dual l).framing`.
- **`exists_swarmSepSingleGropeBalancedCaps_of_withinBodyClearSep_4d`:** Clean adapter into AGY #24's `Nonempty (SwarmSepSingleGropeBalancedCaps Q k)` (`OAI_SwarmSep_CrossShell_SingleGrope4D`).

---

## 3. Axiom & Independent Gate Verification

### 3.1 `#print axioms` (16/16 exported declarations)
Every `#print axioms` statement across all three files outputs strictly `[propext, Classical.choice, Quot.sound]`:
- `DiagGuide4D` (3): `exists_altBdyBumpShift2D_thresh`, `exists_transverse_straight_chart_4d`, `exists_local_diag_guiding_disc_4d`.
- `TwistStep4D` (5): `discSelfInterSignSum_eq_add_pair_and_zeroSum_of_equiv`, `smoothCap_same_core_range_diffeo_on_simple_4d`, `exists_cap_insert_balanced_2kink_4d`, `exists_altBdyTwist_pm_one_crossBalanced_4d`, `exists_altBdyTwist_pm_one_4d`.
- `SingleGrope4D` (8): `altBdy_contractGenus1_crossBalanced`, `exists_v3_exterior_dual_crossBalanced_ST`, `exists_v3_stage2_altBdyTwist_pm_one_4d`, `exists_v3_stage2_cap_balanced_4d`, `exists_tripleFree_transverse_balanced_capFamily_4d`, `exists_v3_singleGrope_allCaps_balanced_4d`, `exists_v3_singleGrope_balanced_and_localCoreSeparated_4d`, `exists_swarmSepSingleGropeBalancedCaps_of_withinBodyClearSep_4d`.

### 3.2 Rooted `coord_lead/tools/gate_file.sh` Transitive Closure Walks (`10/10` PASS)

All walks executed with `GATE_SCRATCH=/tmp/gate_sep_altbdy` against overlay `Poincare4DModern/Accept/.direct`:

| Module | Root (`Poincare4DModern.Core.*`) | Visited | Axioms | `sorryAx_reached` | `unknown` | `unsafe_or_partial` | Warnings | Exit |
|---|---|---:|---|---|---|---|---:|---:|
| `DiagGuide4D` | `exists_local_diag_guiding_disc_4d` | 39,336 | `[propext, Quot.sound, Classical.choice]` | `false` | `0` | `0` | `0` | `0` |
| `TwistStep4D` | `exists_altBdyTwist_pm_one_crossBalanced_4d` | 41,891 | `[propext, Quot.sound, Classical.choice]` | `false` | `0` | `0` | `0` | `0` |
| `SingleGrope4D` | `altBdy_contractGenus1_crossBalanced` | 47,890 | `[propext, Quot.sound, Classical.choice]` | `false` | `0` | `0` | `0` | `0` |
| `SingleGrope4D` | `exists_v3_exterior_dual_crossBalanced_ST` | 52,586 | `[propext, Quot.sound, Classical.choice]` | `false` | `0` | `0` | `0` | `0` |
| `SingleGrope4D` | `exists_v3_stage2_altBdyTwist_pm_one_4d` | 53,424 | `[propext, Quot.sound, Classical.choice]` | `false` | `0` | `0` | `0` | `0` |
| `SingleGrope4D` | `exists_v3_stage2_cap_balanced_4d` | 53,427 | `[propext, Quot.sound, Classical.choice]` | `false` | `0` | `0` | `0` | `0` |
| `SingleGrope4D` | `exists_tripleFree_transverse_balanced_capFamily_4d` | 45,168 | `[Classical.choice, propext, Quot.sound]` | `false` | `0` | `0` | `0` | `0` |
| `SingleGrope4D` | `exists_v3_singleGrope_allCaps_balanced_4d` | 53,538 | `[Classical.choice, propext, Quot.sound]` | `false` | `0` | `0` | `0` | `0` |
| `SingleGrope4D` | `exists_v3_singleGrope_balanced_and_localCoreSeparated_4d` | 53,666 | `[propext, Quot.sound, Classical.choice]` | `false` | `0` | `0` | `0` | `0` |
| `SingleGrope4D` | `exists_swarmSepSingleGropeBalancedCaps_of_withinBodyClearSep_4d` | 46,665 | `[propext, Quot.sound, Classical.choice]` | `false` | `0` | `0` | `0` | `0` |

---

## 4. Fixes Applied in AGY #23 v3 Resume Session

1. **`OAI_SwarmSep_AltBdyTwist_TwistStep4D.lean`** (rebuilt to fresh `16M` `.olean`):
   - Explicit inequality coercions inside `IsPreconnected` split around line 2640 (`show ‖q₀‖ < 1 - δ_s by linarith [hq₀_lt_half, hδs_le]` and explicit `hw1'`/`hw2'`).
   - Replaced 3 `haveI` on `Prop`-valued `Finite` with `have` (eliminating all 3 `linter.style.haveILetI` warnings).
   - Passed explicit integrand to `sum_toFinset_eq_fintype_sum hfin_cr` for `hcr_zero`.
   - Replaced `∘`-sensitive `rw` calls on `hinv_nhds` / `hfwd_nhds` with direct `.trans` chains and explicit `ClosedD2` subtype witnesses.
2. **`OAI_SwarmSep_AltBdyTwist_SingleGrope4D.lean`** (built to fresh `10M` `.olean`):
   - Replaced private `D₀.radZoom_orderedDP_sum_zero` call with direct derivation from `SmoothCap4D.radZoom_signSum` + `orderedDPSet4D_sum_even`.
   - Replaced `disjoint_empty_left` / `disjoint_empty_right` with `Set.empty_disjoint` / `Set.disjoint_empty`.
   - Hardened `altBdy_sum_toFinset_eq_fintype_sum` (forward rewrites), `hC_core_germ`, `hp2_ev` (`c0, r0` unfolding), `e_cr`, and `e_self` surjectivity rewrites.
   - Fixed swapped `(C j) (hCbij i)` argument order in `disc_pert_transverse_stability_disc` and placed `set_option maxHeartbeats 800000 in` above the doc comment of `exists_tripleFree_transverse_balanced_discFamily_4d`.
   - Replaced `congrArg (selfInterSignSum4D orient)` with `unfold discSelfInterSignSum selfInterSignSum4D` + core-map rewrite, generalized `j = i` for `h3`, and used `Prod.mk.inj` to disambiguate implicit product types.

---

## 5. Honest Mathematical Assessment & Exact Remaining Gap

**Completely closed (100% unconditionally):**
- **Algebraic balancing (`discSelfInterSignSum = 0`) at fixed framed boundary** for every single Stage-2 cap `i : Height2CapIndex (G_W k)` of every V3 height-2 grope `G_W k`, even when both `D_self` and `D_dual` are **arbitrary immersed caps with transverse self-double-points and mutual crossings**, staying strictly inside `altBdySingleGropeRoom Q k ⊆ interior (N₀ k) ∩ OG.obstacleWExtᶜ`, disjoint from ALL bodies `(G_W l).bodyCarrier` (including `l = k`), ALL dual spheres `(Q.dual l).framing`, and `OG.obstacleWExt`, and upgraded to a jointly transverse, jointly finite, jointly triple-free family (`exists_v3_singleGrope_allCaps_balanced_4d`).
- **Simultaneous algebraic balancing + within-grope pairwise core disjointness** avoiding `(G_W k).stage1.toThickened.thickening`, all foreign bodies `(G_W l).bodyCarrier` (`l ≠ k`), all duals `(Q.dual l).framing`, and `OG.obstacleWExt` (`exists_v3_singleGrope_balanced_and_localCoreSeparated_4d`).

**Exact remaining gap to unconditional `Nonempty (SwarmSepSingleGropeBalancedCaps Q k)`:**
- Discharging the premise `hWithin` of `exists_swarmSepSingleGropeBalancedCaps_of_withinBodyClearSep_4d` — i.e., eliminating *within-grope* geometric cross-intersections `range (D i).disc.core ∩ range (D j).disc.core` (`i ≠ j`) among arbitrary **immersed** balanced Stage-2 caps while *simultaneously* preserving open-base disjointness from `(G_W k)`'s **own Stage-2 tori** (not just `stage1.thickening`), keeping boundaries `height2CapBoundary (G_W k) i` fixed, and avoiding all `Q.dual l`.
- As formally documented in sibling modules (`OAI_SwarmSep_NormalExit4D`, `OAI_SwarmSep_CrossShell_SingleGrope4D.swarm_crossShell_nativePush_obstructed_on_singleGrope`, and `OAI_SwarmSep_CrossShell_IterElim4D.swarm_crossShell_nonEmbeddedDual_collision_obstruction`), native pushing across `height2CapBoundary (G_W k) j` exits into Stage-2 of `(G_W k).bodyCarrier`, whereas tubing into small normal offsets of an *immersed* dual cap `D_dual` creates new geometric intersections with `D_dual` (and with `D_j` itself when `i = dual j`). Any future routine eliminating geometric cap-cap crossings on `G_W k` body-clearly while preserving `discSelfInterSignSum = 0` plugs directly into `exists_v3_singleGrope_allCaps_balanced_4d` + `exists_swarmSepSingleGropeBalancedCaps_of_withinBodyClearSep_4d` and thence into AGY #24's gated `OAI_SwarmSep_CrossShell_GlobalSep4D`.
