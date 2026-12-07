# SWARM W08 Report — Frontier #2 v4 Module 08: Clause 6 (`cap_inter_central`, Signed Cap-Loop Fillings Avoiding `bodyObstacle_v4`) & `SwarmCliffordModelLiftEq` Canonical Witness

- **Worker**: AGY Worker #8 (Frontier #2 v4 — Module 08)
- **Date**: 2026-12-06
- **Status**: **COMPLETE & VERIFIED** (both modules compiled cleanly via single-target `lake build`, 0 errors, 0 file-local warnings, 0 `sorry`/custom `axiom`/anonymous `instance`, all 43 `#print axioms` strictly `[propext, Classical.choice, Quot.sound]`, all 8 flagship `gate_file.sh` walks exit 0 with `sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []`).

---

## 1. Deliverables, Hashes & Build Verification

### Created Files (Exclusive Write Ownership Respected; `git diff --name-only` empty)

| File | Lines | Bytes | SHA-256 | Compiled `.olean` Bytes |
| :--- | ---: | ---: | :--- | ---: |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney08A_CanonAndCentral4D.lean` | 1531 | 89,898 | `430e8af168efa786f3a6dca5ba1a8c6c8677dbe74e85373a30ce4b2fbc950df9` | 2,817,848 |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmWhitney08_Clause6AndCanon4D.lean` | 1620 | 96,124 | `8007c176c865eb594132983bec3a12b0339b9f37d02f8e0efa0068e9dd3fddcd` | 2,677,808 |
| `coord_lead/W2/P1A/SWARM_W08_REPORT.md` | this file | — | — | — |

### Single-Target Builds
```bash
PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney08A_CanonAndCentral4D
# Build completed successfully (3823 jobs). Exit 0. 0 file-local warnings.

PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney08_Clause6AndCanon4D
# Build completed successfully (3824 jobs). Exit 0. 0 file-local warnings.
```

### Hygiene Audit
- Word-level regex `\b(sorry|admit|axiom|instance)\b`:
  - `SwarmWhitney08A_CanonAndCentral4D.lean`: **0 matches**.
  - `SwarmWhitney08_Clause6AndCanon4D.lean`: **0 code matches** (1 English docstring match `"for instance"` on line 988).
- All 43 `#print axioms` checks (20 in `08A`, 23 in `08`): strictly **`[propext, Classical.choice, Quot.sound]`**.
- Zero tracked files modified (`git diff --name-only` is empty).

### `coord_lead/tools/gate_file.sh` Walk Results (Overlay: `.lake/build/lib/lean`)

| Root Declaration | File | Visited | Axioms | `sorryAx_reached` | `unknown` | `unsafe_or_partial` | Exit |
| :--- | :--- | ---: | :--- | :--- | :--- | :--- | ---: |
| `Poincare4DModern.Core.swarmW08_liftEq_of_w05CliffordModel` | `08A` | 49,521 | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` | `0 []` | `0` |
| `Poincare4DModern.Core.P1APreparedStage3Output_piece.swarmW08_badCentral` | `08A` | 47,104 | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` | `0 []` | `0` |
| `Poincare4DModern.Core.swarmW08_exists_cap_central_reparam` | `08A` | 48,200 | `[Classical.choice, Quot.sound, propext]` | `false` | `0 []` | `0 []` | `0` |
| `Poincare4DModern.Core.swarmW08_exists_whitneySegLoop_fill_avoid_Oext` | `08` | 51,207 | `[propext, Classical.choice, Quot.sound]` | `false` | `0 []` | `0 []` | `0` |
| `Poincare4DModern.Core.swarmW08_exists_cleanCharts_avoid_fillingDiscs` | `08` | 41,201 | `[Classical.choice, propext, Quot.sound]` | `false` | `0 []` | `0 []` | `0` |
| `Poincare4DModern.Core.swarmW08_fillingDisc_of_segHomotopy` | `08` | 19,373 | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` | `0 []` | `0` |
| `Poincare4DModern.Core.swarmW08_upgrade_piece_to_v4_canon_of_w05` | `08` | 49,678 | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` | `0 []` | `0` |
| `Poincare4DModern.Core.swarmW08_upgrade_piece_to_v4_canon_of_empty` | `08` | 49,564 | `[propext, Quot.sound, Classical.choice]` | `false` | `0 []` | `0 []` | `0` |

---

## 2. Theorem Inventory

### A. `BKKPR15_16Stage4_SwarmWhitney08A_CanonAndCentral4D.lean` (20 audited exports)

1. **Clean Corner Chart Shrinking & Obstacle Clearance**:
   - `swarmW08_cleanChart_body_clear`, `swarmW08_cleanChart_puncture_clear`: derive body-thickening and puncture-cap disjointness from `stage3WhitneyObstacle P S.F'` directly from corner-chart cleanliness on `closedBall 0 4`.
   - `SmoothChart4D.swarmW08Shrink`, `SmoothTransverseChart.swarmW08Shrink`: rescaling any corner chart by `0 < c ≤ 1` (`scale ↦ c * scale`, `radius ↦ c * radius`).
   - `SmoothTransverseChart.swarmW08Shrink_clean`: preserves cleanliness on `closedBall 0 4`.
   - `SmoothTransverseChart.swarmW08Shrink_quarterNormalForm`: preserves `ModelWhitneyQuarter` normal form.
   - `swarmW08_exists_shrink_disjoint_closed`: given ANY closed set `Z` missing the corner center `p`, chooses `0 < c ≤ 1` so `(T.swarmW08Shrink hc0 hc1).chart.imgBall` is disjoint from `Z`.

2. **Canonical `SwarmCliffordModelLiftEq` Witness & Clause 1 + Clause 5 Dischargers**:
   - `swarmW08_liftEq_of_cleanLift`: proves ALL 4 fields of `SwarmCliffordModelLiftEq Qv` (`body_thickening_eq`, `puncture_framing_eq`, `basisA_map_eq`, `basisB_map_eq`) unconditionally whenever `Qv.clifford_model k` equals `swarmLiftCliffordModel` at `Qv.Q.cornerChart k`.
   - `swarmW08_liftEq_of_w05CliffordModel`: direct specialization to Module 05's `swarmW05CleanCornerChart` + `swarmW05CliffordModel`.
   - `swarmW08_liftEq_of_directFields`: proves `SwarmCliffordModelLiftEq Qv` directly from `clifford_model` agreement without referencing `swarmLiftCliffordModel`.
   - `swarmW08_clause1_and_clause5_of_liftedModel`: discharges ALL 5 Clause-1 puncture fields (`torusPuncture_cap`, `_eq`, `_inj`, `_open_disj_body`, `_seam_smooth`) AND ALL 6 Clause-5 Clifford-model agreement fields (`clifford_model`, `_bSigma_map`, `_thickening_eq`, `_puncture_eq`, `_basisA_map`, `_basisB_map`) from any `SwarmLiftedCliffordModel` family matching `Q.b_Sigma`, `Q.transverse_model`, and `Q.torusPuncture`.

3. **Unconditional `BadCentral` for Every `P1APreparedStage3Output_piece`**:
   - `P1APreparedStage3Output_piece.swarmW08_badCentral`: **100% UNCONDITIONAL** proof of `Q.BadCentral` (every point in `Q.whitneyBad k` satisfies `‖x‖ < 1/2`) for EVERY `Q : P1APreparedStage3Output_piece η_fill P`!
     - Cross-disc hits (`k ≠ l`) with `‖x‖ ≥ 1/2` land on `outerCollar k` via `Q.inner_match`, contradicting `Q.foreign_core_clear l k`.
     - Self-hits (`k = l, x ≠ y`) with `‖x‖ ≥ 1/2` lie in `Q.bandStart k < ‖x‖ < 1`; applying the Inverse Function Theorem (`Q.S.whitney_bij_fderiv`) + `Q.band_regular_injective` shows an entire open neighborhood of `y` in `ClosedD2` would produce distinct self-double-points near `x`, contradicting `Q.S.whitney_finite_dp k`.

4. **Orientation-Preserving Radial Cap Reparametrization (`cap_inter_central` Preserving `capB_matches_model_collar`)**:
   - `SmoothEucDiffeo.swarmW08_det_pos_of_fix_outer`: any `SmoothEucDiffeo 2` equal to `id` on an outer annulus has strictly positive Jacobian determinant everywhere (connectedness + IVT on `det`).
   - `SwarmW08CapParam` & `swarmW08_exists_radialShrinkParam`: using `exists_2d_disc_moving_diffeo` (`m = 1, u = v = 0, δ = R', ρ = 1/3, η = (1 - R')/2`), constructs an orientation-preserving `SmoothEucDiffeo 2` fixing `{1 - η/4 ≤ ‖u‖}` pointwise and acting as **EXACT LINEAR SCALING `u ↦ (3 * R') • u` on `closedBall 0 (1/3)`**.
   - `SmoothCap4D.swarmW08Reparam`: reparametrizes any `SmoothCap4D b` while fixing the boundary collar pointwise.
   - `SmoothCap4D.swarmW08Reparam_manifoldTransverseSign4D`: proves exact invariance of `manifoldTransverseSign4D P.orient` under reparametrization.
   - `SmoothCap4D.swarmW08Reparam_transverse`: proves exact invariance of `IsManifoldTransverseAt 4`.
   - `SmoothCap4D.swarmW08Reparam_whitneySegLoop_eq`: proves **EXACT POINTWISE EQUALITY** of `whitneySegLoop` whenever the reparametrization acts linearly on the disk containing the intersection points (zero homotopy!).
   - `swarmW08_cap_bad_finite`: finiteness of all cap-cap and cap-self intersection preimages on each transverse cap.
   - `swarmW08_exists_cap_central_reparam`: simultaneously reparametrizes all `capA` caps to pull every cap-cap and cap-self intersection into `‖u‖ < 1/2` while leaving every `capB` as `SwarmW08CapParam.refl` (preserving `capB_matches_model_collar`, `cap_transverse`, `manifoldTransverseSign4D P.orient`, and `whitneySegLoop` pointwise!).

---

### B. `BKKPR15_16Stage4_SwarmWhitney08_Clause6AndCanon4D.lean` (23 audited exports)

1. **Section 1 — Signed Combinatorics & Genuine `manifoldTransverseSign4D` Bridge**:
   - `swarmW08_exists_oppositeSign_involution`: any finite type with `s : α → Bool` and vanishing signed sum admits a fixed-point-free opposite-sign involution `inv`.
   - `swarmW08_boolSign_eq_manifoldTransverseSign4D`: at any transverse intersection point, `(if decide (0 < manifoldTransverseSign4D orient α β x y) then 1 else -1) = manifoldTransverseSign4D orient α β x y`.

2. **Section 2 — Unconditional `ControlledWhitneyPairing` & Clause-6 Signed Triviality Builders**:
   - `swarmW08_controlledWhitneyPairing_of_cap`: **100% UNCONDITIONAL** builder of `ControlledWhitneyPairing r (stage4PieceRadius_A3 η_fill) (stage3WhitneyObstacle P Q.S.F') (f x₁) (f x₂)` inside ANY cap `f` via the straight segment `x₁ → x₂`.
   - `swarmW08_signedDistinct_of_involution`, `swarmW08_signedDistinct_of_involution_sign_eq`, `swarmW08_signedDistinct_of_sum_zero`: construct literal `SignedDeltaAlgebraicallyTrivial` witnesses with exact `manifoldTransverseSign4D P.orient` signs.
   - `swarmW08_signedSelf_of_involution`, `swarmW08_signedSelf_of_involution_sign_eq`, `swarmW08_signedSelf_of_sum_zero`: construct literal `SignedDiscSelfIntersectionTrivial4D` witnesses with exact `manifoldTransverseSign4D P.orient` signs.

3. **Section 3 — Controlled `whitneySegLoop` Filling Discs & `bodyObstacle_v4` Avoidance**:
   - `swarmW08_stage4PieceRadius_le_chain3_outer`, `swarmW08_whitneySegLoop_small_and_avoid_Oext`: every cap `whitneySegLoop` has control diameter `< p1aRebasedOuterRadius η_fill` and avoids `O_ext = stage3WhitneyObstacle P Q.S.F' ∪ ⋃ m, (Q.S.outerCollar m).collarMap '' outerCollarClosedHalf`.
   - `swarmW08_exists_whitneySegLoop_fill_avoid_Oext`: **100% UNCONDITIONAL** `η_fill`-controlled filling disc `D : C(ClosedD2, M)` of EVERY cap `whitneySegLoop` avoiding `O_ext` (via `Q.toOG.one_connected_compl_eta`).
   - `swarmW08_disjoint_bodyObstacle_v4_iff`: exact decomposition of `Disjoint S Q.bodyObstacle_v4` into `O_ext`-avoidance plus Clifford-torus/puncture avoidance `∀ m, Disjoint S (body_m.thickening ∪ range torusPuncture_m.framing)`.
   - `swarmW08_fillingDisc_of_segHomotopy`: collapses ANY continuous endpoint-preserving homotopy `H : [0,1]² → X` between `t ↦ f (closedD2Seg x₁ x₂ t)` and `t ↦ g (closedD2Seg y₁ y₂ t)` into an exact continuous filling disc `D : C(ClosedD2, X)` with pointwise boundary `whitneySegLoop` and `Set.range D ⊆ Set.range H` (continuity at poles `|u₀| = 1` proved cleanly via `generalized_tube_lemma`).
   - `swarmW08_locallyFinite_fillingDiscs_of_anchors`: proves automatic local finiteness (hence closed union!) of any controlled family of filling discs anchored with finite fibers on a locally finite family.
   - `swarmW08_exists_cleanCharts_avoid_fillingDiscs`: shrinks Module 05's `swarmW05CleanCornerChart` at every corner `k : S.κ` so that EVERY lifted Clifford body thickening & puncture `W.model.toThickened.thickening ∪ Set.range W.punctureCap.disc.framing` is **100% DISJOINT** from ANY locally finite family of filling discs in `M \ stage3WhitneyObstacle P S.F'`, while preserving cleanliness on `closedBall 0 4` and `SwarmCliffordModelLiftEq`.

4. **Section 4 — Open-Interior Cap Hits, `EmbeddedCappedSurface4D` Reparametrization, & `CrossGeneric_v4`**:
   - `swarmW08_cap_inter_open`: proves `‖(x : Euc 2)‖ < 1` for every cap intersection from `cap_foreign_body_clear`, `open_disj_bdy`, `body.basis_pairwiseDisjoint`, and `hOtherBasis`.
   - `EmbeddedCappedSurface4D.swarmW08ReparamCaps`, `EmbeddedCappedSurface4D.swarmW08ReparamCaps_carrier`: reparametrizes all caps of an `EmbeddedCappedSurface4D` preserving `body`, `carrier`, and `capB` (when `a (Sum.inr _) = SwarmW08CapParam.refl`).
   - `swarmW08_crossGeneric_v4_of_fields`: packages `Q.CrossGeneric_v4`, `Q.CrossGeneric`, and `∀ k, (Q.whitneyBad k).Finite`.

5. **Section 5 — Master `P1APreparedStage3Output_piece` → `P1APreparedStage3Output_v4` + `SwarmCliffordModelLiftEq` Upgrade Bridges**:
   - `swarmW08_upgrade_piece_to_v4_canon`: master upgrade constructor discharging Clause 1 (all 5 fields), `badCentral` (unconditionally), Clause 5 Clifford-model agreements (all 6 fields), genuine-sign `SignedDeltaAlgebraicallyTrivial` / `SignedDiscSelfIntersectionTrivial4D` with unconditional `ControlledWhitneyPairing`, and all 4 fields of `SwarmCliffordModelLiftEq Qv`.
   - `swarmW08_upgrade_piece_to_v4_canon_of_w05`: specialization to Module 05's `swarmW05CleanCornerChart` + `swarmW05CliffordModel` (automatically discharging corner-chart cleanliness via `swarmW05CleanCornerChart_clean`).
   - `swarmW08_upgrade_piece_to_v4_canon_of_empty`: **100% UNCONDITIONAL** non-vacuity upgrade for any empty-index `Q : P1APreparedStage3Output_piece η_fill P` (`IsEmpty Q.S.κ`).

---

## 3. Brutally Honest Accounting of What Is Proved vs. Remaining Upstream Obligations

### Unconditionally Discharged in Module 08 (Zero Extra Geometric Hypotheses)
1. **All 4 fields of `SwarmCliffordModelLiftEq Qv`** whenever `Qv` uses `swarmW05CliffordModel` / `swarmLiftCliffordModel` at clean corner charts.
2. **All 5 Clause-1 puncture fields** and **all 6 Clause-5 Clifford-model agreement fields** whenever `Q`'s body and puncture come from `SwarmLiftedCliffordModel`.
3. **`Q.BadCentral`** (`∀ k, ∀ x ∈ Q.whitneyBad k, ‖x‖ < 1/2`) for **EVERY** `Q : P1APreparedStage3Output_piece η_fill P`.
4. **`ControlledWhitneyPairing r (stage4PieceRadius_A3 η_fill) (stage3WhitneyObstacle P Q.S.F')`** for every pair of coincidences on any cap.
5. **Every cap `whitneySegLoop` has an `η_fill`-controlled continuous filling disc `D` avoiding `O_ext`** (`stage3WhitneyObstacle P Q.S.F' ∪ ⋃ outerCollarClosedHalf`) unconditionally from `Q.toOG.one_connected_compl_eta`.
6. **Exact orientation-preserving radial cap centralization** (`cap_inter_central` preserving `capB_matches_model_collar`, `cap_transverse`, `manifoldTransverseSign4D P.orient`, and `whitneySegLoop` pointwise identically).
7. **Both topological `bodyObstacle_v4`-avoidance engines**:
   - **Pre-Clifford Chart Shrinking** (`swarmW08_locallyFinite_fillingDiscs_of_anchors` + `swarmW08_exists_cleanCharts_avoid_fillingDiscs`) making all lifted Clifford tori & punctures disjoint from any locally finite family of `G'–G'` filling discs in `M \ stage3WhitneyObstacle`;
   - **Segment-Homotopy Disc Collapse** (`swarmW08_fillingDisc_of_segHomotopy`) turning any endpoint-preserving homotopy `H : [0,1]² → M \ bodyObstacle_v4` (from parallel-sheet / contraction finger discs) into an exact `whitneySegLoop` filling disc `D` with `Set.range D ⊆ Set.range H`.
8. **Empty-index non-vacuity** (`swarmW08_upgrade_piece_to_v4_canon_of_empty`).

### Genuine Mathematical / Upstream Residuals (NOT Derivable Black-Box from a Bare `P1APreparedStage3Output_piece`)
1. **Why `Disjoint (Set.range D) Q.bodyObstacle_v4` cannot be upgraded purely black-box from `M \ O_ext`**:
   - Removing each Clifford torus thickening `T_m := body_m.thickening ∪ range torusPuncture_m.framing ⊂ B⁴(4)` introduces a genuine linking obstruction `H₁(B⁴ \ T²) ≅ ℤ` (and `π₁((B⁴ \ (PlaneA ∪ PlaneB)) \ N(T²)) ≅ ℤ³`, whose meridian `μ_m` is nontrivial in `H₁(M \ T_m)` because `[T_m] = 0 ∈ H₂(M)`).
   - Consequently, an arbitrary filling disc `D` in `M \ O_ext` returned by `Q.toOG.one_connected_compl_eta` is **not** automatically disjoint from `⋃ m, T_m` (and an arbitrary loop on `C_k ∪ C_l` can genuinely link `T_m` unless constructed geometrically from `G'`-tubes and contraction finger-moves).
   - Upstream construction of `P1APreparedStage3Output_piece` (Modules 04/06/07 & Frontier #2 integration) supplies `hDistinctPairFill` / `hSelfPairFill` by combining the two Module 08 engines:
     - **For `G'–G'` cap-intersection pairs**: first build the locally finite family of `η_fill`-controlled filling discs in `M \ O_ext` for the dual-sphere `G'` intersections (whose algebraic intersection sum vanishes by `S.G'` geometry), then apply **`swarmW08_exists_cleanCharts_avoid_fillingDiscs`** to shrink every corner chart `swarmW05CleanCornerChart` strictly inside the open complement of those discs before lifting `swarmLiftCliffordModel`!
     - **For parallel-sheet / contraction-neck cap-intersection pairs**: the pair `(p, inv p)` arises from opposite-sign parallel copies of the same contracted cap, joined by a finger-disc homotopy `H : [0,1]² → M \ bodyObstacle_v4` along the parallel thickening; applying **`swarmW08_fillingDisc_of_segHomotopy`** directly outputs the exact `whitneySegLoop` filling disc `D` avoiding `bodyObstacle_v4`!
2. **Interaction of `cap_inter_central` with `PreparedFramedPipeReplacement`**:
   - `P1APreparedStage3Output_piece.final_tubing` asserts pointwise `PreparedFramedPipeReplacement` (`D'.framing = D.framing` outside `closedBall T.x₀ T.ρ₀`).
   - Therefore, in Frontier #2 integration, `cap_inter_central` + `capB_matches_model_collar` is cleanly achieved either (a) by placing all pipe balls `closedBall T.x₀ T.ρ₀` inside `‖u‖ < 1/2` during tubing (so `capB` on `{1/2 ≤ ‖u‖}` remains verbatim `swarmModelMeridianB.framing` and every cap intersection lies inside `‖u‖ < 1/2`), or (b) by choosing the linear radius `R'` of `swarmW08_exists_cap_central_reparam` large enough to cover both `swarmW08CapBad` and all pipe balls so linear scaling conjugates `SmoothPipeTubingData`.
3. **Remaining upstream inputs to `swarmW08_upgrade_piece_to_v4_canon_of_w05`**:
   - Constructing the actual `Q : P1APreparedStage3Output_piece η_fill P` (Modules 04/06/07),
   - Clauses 2–3 & 5 geometric clearances (`torusPuncture_collar_clear`, `torusPuncture_foreign_clear`, `cap_foreign_body_clear`, `cap_puncture_clear`, `body_foreign_whitney_clear`, `body_own_whitney_model`, `capB_matches_model_collar`),
   - Transversality / triple-free genericity (`crossGeneric_v4`, `cap_transverse`),
   - Geometric opposite-sign pairing + `bodyObstacle_v4`-avoiding filling discs (`hDistinctPairFill`, `hSelfPairFill`) assembled via Module 08's two engines above.
