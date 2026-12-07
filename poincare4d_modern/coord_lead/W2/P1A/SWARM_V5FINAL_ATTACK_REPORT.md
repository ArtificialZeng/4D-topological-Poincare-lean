# AGY #67 — 30-Minute Adversarial Attack Report on Frozen Frontier #2 Final Spec (`SwarmV5BaseR3`)

**Status:** **HARD `IsEmpty` / `¬` OBSTRUCTION FOUND, FORMALIZED & KERNEL-GATED** (plus 1 missing M1 seam field, 1 boundary-gap witness, and 1 soft M3 convenience field)
**Build:** `lake build` succeeded (`Build completed successfully (3908 jobs)`) across 3 clean `< 900`-line modules (`503`, `786`, `140` lines).
**Axioms:** Strictly `[propext, Classical.choice, Quot.sound]` (`sorryAx_reached=false`, `unknown=0`, `unsafe_or_partial=0` on all 6 gated roots).
**Frozen / Tracked Files Modified:** **NONE** (`git diff --name-only` is empty).

---

## 1. Executive Summary & Headline Findings

Auditing the frozen consolidated Frontier #2 specification (`SwarmV5BaseR3_02A_UnifiedSpec4D.lean`, 861L; `SwarmV5BaseR3_02_UnifiedBaseAndM14D.lean`, 814L) uncovered:

1. **HARD OBSTRUCTION #1 — `northPoleS2` Orientation Jump of `swarmV5SphereCoreAt` (breaks `SwarmV5FinalM2.sym_pair_fill_U`, `SwarmV5FinalM2.sym_pair_fill_sym`, AND downstream M3 punctured-sphere piping!):**
   - `SwarmV5FinalM2.sym_pair_fill_U` (`02A:759–760`) and `SwarmV5FinalM2.sym_pair_fill_sym` (`02A:773–776`) measure oriented 4D intersection signs via `swarmV5SphereCoreAt S q v = S.extMap (sphereReflectTo q (sphereS2HemispherePlus v), 0)`.
   - `sphereReflectTo q` (`BKKPR15_16GeometricRealization4D.lean:413`) is a **discontinuous sign branch**: `id` (`det = +1`) at `q = northPoleS2 = (0, 0, 1)`, and an orthogonal Householder reflection (`det = -1`) for every `q ≠ northPoleS2`.
   - In **every** `SwarmW13SymContractionSphere` (whose `extMap` is pinned to `symLiftExt`), `northPoleS2` lies at `symRadSqB = 0 ≤ 1/64` and is literally the center `u = (0, 0)` of **`+Cap B` (`pre.MB_par k`)**, mapping to `(pre.MB_par k).framing (0, (0, ε / pre.ηM_sym k))`.
   - We prove the **universal pointwise jump identity** across all of `SphereS2` (`swarmV5Final_reflect_vs_local_sign`, transition Jacobian determinant `-4 / (1 + c)² < 0` on `c ≥ 0, q ≠ northPoleS2` and `-4 / (1 - c)² < 0` on `c ≤ 0`):
     $$\operatorname{sgn}_{\mathrm{reflect}}(q, y) = \begin{cases} +\operatorname{sgn}_{\mathrm{local}}(q, y) & q = \mathrm{northPoleS2}, \\ -\operatorname{sgn}_{\mathrm{local}}(q, y) & q \ne \mathrm{northPoleS2}. \end{cases}$$
   - **Global M2 (`sym_pair_fill_U`) consequence (`swarmV5Final_m2_sym_U_local_sign_sum_eq_two_northPole`):** for *every* `m2 : SwarmV5FinalM2 fb pre`,
     $$\sum_{p \in H} \operatorname{sgn}_{\mathrm{local}}(p) = 2 \sum_{\substack{p \in H \\ p.1 = \mathrm{northPoleS2}}} \operatorname{sgn}_{\mathrm{local}}(p).$$
     Whenever `(pre.MB_par k).framing (0, (0, t))` meets `U l b` at a **unique** (or any odd count of) preimage(s) for `t ∈ (0, 1/2]` — e.g., when `U l b` locally coincides with the canonical transverse orthogonal normal fiber `{u = 0}` near `(pre.MB_par k).core 0` — **NO** choice of `ε_sym k ∈ (0, min (1/64) (ηM_sym k / 2)]` escapes `northPoleS2`. While `pre.U_M_par_pair_fill` yields true balanced algebraic intersection number `∑ sgn_local = 0`, the reflected sum is `≡ 2 (mod 4) ≠ 0`, yielding **`IsEmpty (SwarmV5FinalM2 fb pre)`** (`swarmV5Final_m2_isEmpty_of_northPole_odd_and_balanced`, `swarmV5Final_m2_isEmpty_of_unique_northPole_fiber_hit`, `visited=52,534`).
   - **Global M2 (`sym_pair_fill_sym`, diagonal `k = l`) consequence (`swarmV5Final_m2_self_sym_local_sign_sum_eq_four_northPole`):** using 4D swap symmetry (`manifoldTransverseSign4D_swap`),
     $$\sum_{p \in H_{kk}} \operatorname{sgn}_{\mathrm{local}}(p) = 4 \sum_{\substack{p \in H_{kk} \\ p.1 = \mathrm{northPoleS2}}} \operatorname{sgn}_{\mathrm{local}}(p),$$
     yielding **`IsEmpty (SwarmV5FinalM2 fb pre)`** whenever `H_{kk}` is balanced with an odd count of `northPoleS2` self-hits (`swarmV5Final_m2_isEmpty_of_self_sym_northPole_odd_balanced`, `visited=52,537`).
   - **Downstream M3 consequence (`swarmV5Final_m3_piped_punctured_sphere_no_involution`, `visited=52,760`):** even if an adversarial `m2 : SwarmV5FinalM2 fb pre` exists with an odd number of `northPoleS2` hits against `U l b`, M3's continuously-oriented punctured-sphere parametrization around `symHitPole` (`sphere_punctured_param_constant_sign`) has total intersection sign sum `≡ 2 (mod 4) ≠ 0` and admits **NO** sign-reversing involution against `U l b`.
   - **Note on active M2 work:** `SwarmWhitney13_Part2C0b_SignsAndRibbonFill4D.lean:302` (`swarmW13_part2C_symCapB_reflect_sign_eq`) already exhibits the exact `(if p.1 = northPoleS2.1 then 1 else if signPos then -1 else 1)` branch; M2 will hit this directly unless the spec sign chart is fixed.

2. **MISSING M1 SEAM FIELD — `M_par_avoid_foreign_ribBox` omitted from `SwarmV5FinalM1Pre` (`02A:470–472`):**
   - `SwarmV5FinalM1Pre.M_par_avoid_foreign_model` only clears `swarmW09CSymCoreUnivBox ⊆ closedBall 0 (15/8)` (`1.875`), NOT `swarmW09CSymRibUnivBox ⊆ closedBall 0 2`.
   - Concrete witnesses `(-19/10, 0, -1/10, 0) ∈ symRibBoxB ∩ ball 0 2 ∩ swarmW09CSymRibUnivBox \ swarmW09CSymCoreUnivBox` (`swarmV5Final_symRibBoxB_not_subset_coreUnivBox`, `visited=18,199`) and `(-1/10, 0, -19/10, 0)` for `symRibBoxA` (`swarmV5Final_symRibBoxA_not_subset_coreUnivBox`).
   - Note: `Part6A3.T` already proves `T.imgBall_symRib_clear (k, 2/3) l` and `T.g_clear_disj_charts (k, 2/3) l`, so this field is trivially inhabited in `02_UnifiedBaseAndM14D.lean`.

3. **BOUNDARY GAP — `closedBall 0 2` vs `ball 0 2` in `SwarmV5FinalM1Pre.ribBox_avoid_*` (`02A:479–490`):**
   - `symRibBoxB` and `swarmW09CSymRibUnivBox` allow `‖z‖ ≤ 2`, while `ribBox_avoid_{bodyObs,collar,whitney_band,outer_meridian}` only clear `Metric.ball 0 2 ∩ swarmW09CSymRibUnivBox`.
   - Concrete witness `(-8/5, 0, -6/5, 0)` with `‖z‖ = 2` (`swarmV5Final_symRibBoxB_not_subset_ball2`).

4. **SOFT MISSING CONVENIENCE FIELD (M3) — `W'_avoid_U_M_par_segs` omitted from `SwarmV5FinalM2`:**
   - `SwarmV5FinalM2` includes `W'_avoid_U_segs` (for `U ∩ U` chords) and `W'_avoid_U_M_par_hits` (endpoints), but omits avoidance of `U ∩ M_par` straight chords `closedD2SegPath p.1.2 (inv p).1.2` used in `sym_pair_fill_U` (`02A:765`). M3 can work around this via a small ambient diffeomorphism of `ClosedD2` fixing `{1/2 ≤ ‖x‖}` and nudging the finite `U ∩ W'` hit set off the finitely many `U ∩ M_par` chords, or M2 can expose it directly alongside `W'_avoid_U_segs`.

---

## 2. Exact Surgical Fixes (1-Line Spec Patches)

1. **Fix Hard Obstruction #1 (`SwarmV5BaseR3_02A_UnifiedSpec4D.lean:759–760` & `773–776`):**
   Replace `swarmV5SphereCoreAt (sym k).sphere q` evaluated at `0` with the globally orientation-consistent `sphereLocalCoreMap4D (sym k).sphere q` evaluated at `sphereLocalCoord4D q` (matching `sphere_punctured_param_constant_sign` and `swarmV5Seal_symCap{A,B}_sign_eq`):
   ```lean
   -- In sym_pair_fill_U (lines 759–760):
   (∀ p, decide (0 < manifoldTransverseSign4D P.orient
       (sphereLocalCoreMap4D (sym k).sphere (inv p).1.1) gMap
       (sphereLocalCoord4D (inv p).1.1) (inv p).1.2.1) =
     !(decide (0 < manifoldTransverseSign4D P.orient
       (sphereLocalCoreMap4D (sym k).sphere p.1.1) gMap
       (sphereLocalCoord4D p.1.1) p.1.2.1)))
   -- In sym_pair_fill_sym (lines 773–776):
   (∀ p, decide (0 < manifoldTransverseSign4D P.orient
       (sphereLocalCoreMap4D (sym k).sphere (inv p).1.1)
       (sphereLocalCoreMap4D (sym l).sphere (inv p).1.2)
       (sphereLocalCoord4D (inv p).1.1) (sphereLocalCoord4D (inv p).1.2)) =
     !(decide (0 < manifoldTransverseSign4D P.orient
       (sphereLocalCoreMap4D (sym k).sphere p.1.1)
       (sphereLocalCoreMap4D (sym l).sphere p.1.2)
       (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))))
   ```
   *(Transversality assertions `sym_transverse_U_caps` and `sym_transverse_sym` are orientation-independent, so `swarmV5SphereCoreAt` is harmless there, though switching them to `sphereLocalCoreMap4D` as well is even cleaner.)*
   *(Alternative non-breaking note: defining `sphereOrientTo q` to compose with `reflect_e1` when `q = northPoleS2` also eliminates the discontinuity, though `sphereLocalCoreMap4D` already exists in `TwoScaleDETInterface4D.lean:476` with full library support.)*
2. **Fix Missing M1 Field (`SwarmV5BaseR3_02A_UnifiedSpec4D.lean` after line 472):**
   ```lean
   M_par_avoid_foreign_ribBox : ∀ k l, k ≠ l →
     Disjoint (Set.range (MA_par k).framing ∪ Set.range (MB_par k).framing)
       ((C_par l).scaledEmbed '' swarmW09CSymRibUnivBox)
   ```
   Discharged in `02_UnifiedBaseAndM14D.lean` verbatim like `M_par_avoid_foreign_model`, replacing `T.imgBall_symCore_clear` with `T.imgBall_symRib_clear`.

---

## 3. Per-Vector Adversarial Verdict Table

| # | Attack Vector / Field(s) | Verdict | Evidence / Formalized Theorem |
| :--- | :--- | :--- | :--- |
| **1a** | `sym_hit_unique` vs cap-cutout `1/128` & fixed sets (`band`, `bodyDisc`, `own_bodyPunc`) | **SURVIVED** | `M_par_avoid_corner_W`, `M_par_avoid_whitney_band`, `M_par_avoid_orig_body_punc`, `build_sym.framing_disj_*`, `swarmV5Final_bodyDisc_sub_closedBall4`, `swarmV5Final_sym_hit_unique_lt_band`. |
| **1b** | `U_M_par_hit_interior` (`‖u‖^2 < 1/2`) vs cap gluing radius (`1/128`) | **SURVIVED** | Exact scaling `‖u‖^2 = 64 * symRadSq{A,B}` gives `64 * (1/128) = 1/2`. Strict `< 1/2` keeps `ε`-perturbed hits inside `{≤ 1/128}`. |
| **2a** | **`sym_pair_fill_U` orientation sign (`swarmV5SphereCoreAt` at `northPoleS2`)** | **HARD TOPOLOGICAL/SIGN OBSTRUCTION (`IsEmpty`)** | `swarmV5Final_reflect_vs_local_sign` (`36,272`), `swarmV5Final_m2_sym_U_local_sign_sum_eq_two_northPole`, `swarmV5Final_m2_isEmpty_of_northPole_odd_and_balanced`, `swarmV5Final_m2_isEmpty_of_unique_northPole_fiber_hit` (`52,534`), `swarmV5Final_northPole_four_hit_no_involution`. |
| **2b** | **`sym_pair_fill_sym` orientation sign (incl. diagonal `k = l` 4D symmetry)** | **HARD TOPOLOGICAL/SIGN OBSTRUCTION (`IsEmpty`)** | `swarmV5Final_reflect_vs_local_sign_pair`, `swarmV5Final_m2_sym_sym_local_sign_sum_eq_two_xor_northPole`, `swarmV5Final_m2_self_sym_local_sign_sum_eq_four_northPole`, `swarmV5Final_m2_isEmpty_of_self_sym_northPole_odd_balanced` (`52,537`). |
| **2c** | `symCore` self-intersection on `{1/128 < symRadSqB, 1/128 < symRadSqA}` | **SURVIVED** | `symCore_injective` (`Part1A:447`) excludes model-vs-model self-hits; `model_disj_{U,other_sym,own_caps}` exclude remaining model hits. |
| **2d** | `sym_pair_fill_{U,sym}` path avoidance `γS t ≠ symHitPole` & `η_fill` control diam | **SURVIVED** | `symHitPole = (1,0,0)` lies strictly outside `{symRadSq{A,B} ≤ 1/128}`; `HasControlDiameter r η_fill` is strict `<` on compact `range D`, stable under small `O(ε)` boundary ribbons. |
| **2e** | `sym_pair_fill_U` boundary formula continuity at `z = (±1, 0)` | **SURVIVED** | `swarmV5FinalBdyParam (1,0) = 0`, `swarmV5FinalBdyParam (-1,0) = 1`; endpoints match `p` and `inv p`. |
| **3a** | `hW'_env_small_fine` triangle inequality (`chainControlRadius δ 3`) | **SURVIVED** | Exact 3-hop star union (`env m₁ — W₀ l — env m₂`, and `env l` meets `W₀ l` at `sym_q l`): verified by `swarmV5Final_m2_scale_headroom_ok`. |
| **3b** | `hW'_own_bodyPunc`, `hW'_bodyDisc_eq`, `hW'_q_ev`, `hW'_band_eq` fixed-set rigidity | **SURVIVED** | `swarmV5SealBodyModelDisc ⊆ closedBall 0 4` (`swarmV5Final_bodyDisc_sub_closedBall4`); `U_avoid_whitney_in_chart`, `U_cap_avoid_whitney_band`, `hQNF_own_inj`, `W_self_band_clear`, `W_outer_clear` protect all fixed sets. |
| **3c** | `cap_avoid_W'_dp`, `W'_avoid_U_segs`, `W'_avoid_U_M_par_hits` vs fixed regions | **SURVIVED** | Protected on `band` (`U_cap_avoid_whitney_band`), `cornerChart '' closedBall 0 4` (`U_avoid_whitney_in_chart`), and `sym_q` (`U_cap_avoid_sym_q`). `U ∩ U` hits lie in `{‖x‖ < 1/2}`, so `USegSet` is finite 1D. |
| **3d** | `sym_off_diag` (`k ≠ l`) framing vs `W' l` core in fixed regions | **SURVIVED** | `W_foreign_avoid_chart` covers `C_par k '' closedBall 0 2` (incl. `w ≠ 0`); `M_par_avoid_corner_W` & `M_par_avoid_whitney_band` cover caps. |
| **3e** | Adversarial `pre`: **`M_par_avoid_foreign_ribBox`** (`k ≠ l`) | **SOFT MISSING FIELD (missing from `∀ fb pre`)** | `M_par_avoid_foreign_model` only clears `closedBall 0 (15/8)`. Formal witnesses: `swarmV5Final_symRibBoxB_not_subset_coreUnivBox` (`18,199`), `swarmV5Final_symRibBoxA_not_subset_coreUnivBox`. |
| **3f** | Adversarial `pre`: `ribBox_avoid_*` `ball 0 2` vs `symRibBox` `closedBall 0 2` | **SOFT MISSING FIELD (boundary gap)** | Formal witness `(-8/5, 0, -6/5, 0)` with `‖z‖ = 2`: `swarmV5Final_symRibBoxB_not_subset_ball2`. |
| **3g** | Adversarial `pre`: `hε_le_ηM` vs `ηM_sym` lower bound | **SURVIVED** | `hηM_pos` yields `min (1/64) (ηM_sym k / 2) > 0`; `build_sym` at `1/64` also forces `ηM_sym k > 1/48`. |
| **4a** | **M3 punctured-sphere piping sign compatibility with `m2.sym_pair_fill_U`** | **HARD DOWNSTREAM OBSTRUCTION (`¬ ∃ inv`)** | `swarmV5Final_m3_piped_punctured_sphere_no_involution` (`52,760`): odd `northPoleS2` hits force `∑ sgn_piped ≡ 2 (mod 4) ≠ 0`. |
| **4b** | M3 `SwarmV5TubedCapsPackage`: `W'_avoid_U_M_par_segs` | **SOFT MISSING FIELD (workaround via `ClosedD2` diffeo)** | Straight chords between `U ∩ sym` hits in `sym_pair_fill_U` are not explicitly cleared of `U ∩ W'` hits (only endpoints are cleared by `W'_avoid_U_M_par_hits`). |
| **4c** | M3 `SwarmV5TubedCapsPackage`: remaining 25+ structural fields (`cap_small`, `cap_lf`, `cap_outer_eq`, `cap_collar_clear`, `added_*`, `bodyObstacle_v4`) | **SURVIVED** | `sym_avoid_bodyObs` covers `stage3WhitneyObstacle`, `outerCollarClosedHalf`, `thickening`, and `torusPuncture`; `hW'_env_small_fine` + `U_small_fine` close 3-hop `transverse_small`. |

---

## 4. Habitability & Non-Vacuity Witnesses

- **Unconditional `(fb, pre)` habitability:** Every M2/M3 obstruction quantifies over `(fb : SwarmV5FinalBase η_fill P A)` and `(pre : SwarmV5FinalM1Pre fb)`, witnessed unconditionally for every `(η_fill, P, A)` by `Poincare4DModern.Core.swarmV5Final_exists_base_and_m1` (re-exported and kernel-walked as `swarmV5Final_base_and_m1_inhabited`, `visited=59,705`).
- **Pointwise sign-jump non-vacuity:** `swarmV5Final_reflect_vs_local_sign` holds unconditionally for *every* `CInfFramedSphere M K` on *every* smooth oriented 4-manifold `M` and *every* `q : SphereS2`.
- **Combinatorial 4-hit non-vacuity:** `swarmV5Final_northPole_four_hit_no_involution` exhibits the exact 4-element `+Cap B ∪ -Cap B` sign table (`localSigns = ![1, -1, -1, 1]`, sum `0`; `reflectSigns = ![1, 1, 1, -1]`, sum `2`; `IsEmpty` sign-flipping involution on `Fin 4`).
- **Geometric non-vacuity of missing-field witnesses:** Explicit rational points in `Euc4`: `(-19/10, 0, -1/10, 0)` (`‖z‖² = 362/100`), `(-1/10, 0, -19/10, 0)` (`‖z‖² = 362/100`), and `(-8/5, 0, -6/5, 0)` (`‖z‖² = 4`).
- **Note on `huniq` + `hbal` realizability:** In local framing coordinates `(u, v) ∈ ClosedD2 × ClosedD2` of `pre.MB_par k`, the orthogonal plane `{u = 0}` is transversely intersecting `{v = 0}` at `(0, 0)` (`ℝ² × {0} ⋔ {0} × ℝ²`) and satisfies `(0, (0, t)) ∈ {u = 0}` for **every** `t ∈ (0, 1/2]`. Paired with a compensating opposite-sign vertical plane `{u = u₂}` (`0 < ‖u₂‖ < 3/16`), `U l b` satisfies `U_transverse_M_par`, `U_M_par_hit_interior`, `U_M_par_pair_fill`, `hbal` (balanced `∑ sgn_local = 0` on all 4 cap sheets), and `huniq` simultaneously for every `t ∈ (0, 1/2]`. (Constructing a full global `TwoScaleGenuineSmoothCInfDETInput` + `Stage3CassonGeometricData` ambient instance from scratch was left outside the 30-minute timebox.)

---

## 5. File Manifest, Line Counts & SHA-256 Hashes

All 3 created files are strictly `< 900` lines and inside the exclusive write domain (`SwarmV5FinalAttack_*.lean`):

| File | Lines | SHA-256 |
| :--- | ---: | :--- |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalAttack_01A_SignJump4D.lean` | 503 | `bd3d84beef9d8bac0bb5803b2aa75fa87f268d6ee2afa14bc2941ecdc3a9424b` |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalAttack_01_Obstructions4D.lean` | 786 | `404b5d0fb70ec16968a0c8b202480c5fdbb4924c807860093f3f0b909e66d3d8` |
| `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalAttack_02_Audit4D.lean` | 140 | `3dbc18ace349953c6d3400b898376f998703bde60f56acd187c76a7c8cd6d5cf` |

---

## 6. Verbatim `gate_file.sh` Verification Logs

### 1. `Poincare4DModern.Core.swarmV5Final_reflect_vs_local_sign`
```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalAttack_01A_SignJump4D.lean 00:39:17Z sha256=bd3d84beef9d8bac0bb5803b2aa75fa87f268d6ee2afa14bc2941ecdc3a9424b
'Poincare4DModern.Core.swarmV5Final_reflect_vs_local_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
WALK root=Poincare4DModern.Core.swarmV5Final_reflect_vs_local_sign visited=36272
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.swarmV5Final_reflect_vs_local_sign : ∀ {M : Type} [inst : MetricSpace M]
exit=0 00:39:33Z
```

### 2. `Poincare4DModern.Core.swarmV5Final_m2_isEmpty_of_unique_northPole_fiber_hit`
```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalAttack_01_Obstructions4D.lean 00:39:17Z sha256=404b5d0fb70ec16968a0c8b202480c5fdbb4924c807860093f3f0b909e66d3d8
WALK root=Poincare4DModern.Core.swarmV5Final_m2_isEmpty_of_unique_northPole_fiber_hit visited=52534
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.swarmV5Final_m2_isEmpty_of_unique_northPole_fiber_hit : ∀ {M : Type} [inst : MetricSpace M]
exit=0 00:39:33Z
```

### 3. `Poincare4DModern.Core.swarmV5Final_m2_isEmpty_of_self_sym_northPole_odd_balanced`
```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalAttack_01_Obstructions4D.lean 00:39:17Z sha256=404b5d0fb70ec16968a0c8b202480c5fdbb4924c807860093f3f0b909e66d3d8
WALK root=Poincare4DModern.Core.swarmV5Final_m2_isEmpty_of_self_sym_northPole_odd_balanced visited=52537
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.swarmV5Final_m2_isEmpty_of_self_sym_northPole_odd_balanced : ∀ {M : Type} [inst : MetricSpace M]
exit=0 00:39:33Z
```

### 4. `Poincare4DModern.Core.swarmV5Final_m3_piped_punctured_sphere_no_involution`
```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalAttack_01_Obstructions4D.lean 00:39:17Z sha256=404b5d0fb70ec16968a0c8b202480c5fdbb4924c807860093f3f0b909e66d3d8
WALK root=Poincare4DModern.Core.swarmV5Final_m3_piped_punctured_sphere_no_involution visited=52760
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.swarmV5Final_m3_piped_punctured_sphere_no_involution : ∀ {M : Type} [inst : MetricSpace M]
exit=0 00:39:33Z
```

### 5. `Poincare4DModern.Core.swarmV5Final_symRibBoxB_not_subset_coreUnivBox`
```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalAttack_02_Audit4D.lean 00:39:17Z sha256=3dbc18ace349953c6d3400b898376f998703bde60f56acd187c76a7c8cd6d5cf
WALK root=Poincare4DModern.Core.swarmV5Final_symRibBoxB_not_subset_coreUnivBox visited=18199
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarmV5Final_symRibBoxB_not_subset_coreUnivBox : ∃ z ∈ Poincare4DModern.Core.symRibBoxB,
exit=0 00:39:27Z
```

### 6. `Poincare4DModern.Core.swarmV5Final_base_and_m1_inhabited` (Habitability Witness)
```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5FinalAttack_02_Audit4D.lean 00:39:17Z sha256=3dbc18ace349953c6d3400b898376f998703bde60f56acd187c76a7c8cd6d5cf
'Poincare4DModern.Core.swarmV5Final_base_and_m1_inhabited' depends on axioms: [propext, Classical.choice, Quot.sound]
WALK root=Poincare4DModern.Core.swarmV5Final_base_and_m1_inhabited visited=59705
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.swarmV5Final_base_and_m1_inhabited : ∀ {M : Type} [inst : MetricSpace M]
exit=0 00:39:35Z
```

### 7. Dirty-Tree Check
```text
GIT_DIFF=[]
```
