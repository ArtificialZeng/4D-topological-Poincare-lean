# AGY #65 — Fast Top-Down R3 M3 Skeleton & Missing-Field Audit Report

- **Mission**: `coord_lead/W2/CLAUDE_LEAD_MSG_05.md` §3 (top-down M3 skeleton on R3 `Part2A_LocalPatchTransportAndR2Audit4D.lean` targeting `SwarmV5TubedCapsPackage m2.S3'`).
- **Compiled & Gated File**: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5M3Skel_01_TopDownSkeleton4D.lean` (`492` lines, 0 `sorry`, 0 warnings, strictly `[propext, Quot.sound, Classical.choice]`).
- **SHA-256**: `6b320eb5af6bab85d4b7383d83ba4b232ed972e6853182119b8805d9dac3a53f`

---

## 1. Executive Summary

1. **25 of 30 fields of `SwarmV5TubedCapsPackage m2.S3'` assemble directly** from `(base, pre, m2)` + `SwarmV5M3MissingInputs` + Sub-lemma M3.1 (framed piping `D_capA`/`D_capB` + `pipeSet`/`hitIdx`), proved verbatim inside `swarmV5M3Skel_build_tubedCapsPackage`:
   - **10/30 fields** (`meridianA/B_raw*`, `meridianA/B_tubed*`, `meridianA/B_dual_tube`, `meridianA/B_tubed_clear`) pass straight through from `base.U` definitionally.
   - **6 R2-style `sym_*` fields are NOT missing in R3**: `sym_avoid_obs`, `sym_avoid_collar`, `sym_avoid_orig_body_punc`, `sym_avoid_outer_meridian`, `sym_lf`, and `sym_small` are ALL proved in Section 1 as 2-line corollaries of `pre.env_*` + `(m2.sym k).framing_subset ⊆ pre.closedEnvelope k`.
   - **`transverse_lf` is NOT missing in R3**: proved directly from `base.U.transverse_lf`, `m2.hW'_lf`, and `pre.env_lf` via `swarmW13_locallyFinite_starUnion`.
   - **`capA/B_outer_eq`, `added_outer_meridian`, and `SmoothCap4D.open_disj_bdy` need NO missing inputs**: already discharged by `m2.cap_whitney_hit_lt_half`, `base.U.meridian*_tubed_outer_eq`, `pre.env_avoid_outer_meridian`, and `m2.hW'_outer_meridian_disj`.
2. **Exact Missing Inputs from R3 (19 named fields, mechanically stage-partitioned by Lean's type system)**:
   - **`SwarmV5M3MissingBase base` (`BASE`, 3 fields)**: `U_small_fine`, `W_small_doubleFine`, `U_g_disj_charts`.
   - **`SwarmV5M3MissingM1 base pre` (`M1`, 5 fields — ALL 5 ALREADY PROVED IN `Part6A3`)**: `env_small_doubleFine`, `U_transverse_M_par`, `M_par_transverse`, `U_M_par_hit_interior`, `M_par_hit_interior`.
   - **`SwarmV5M3MissingM2 base pre m2` (`M2`, 11 fields)**: `hW'_env_small_fine`, `hW'_band_self_avoid`, `hW'_bodyDisc_eq`, `cap_avoid_W'_dp`, `W'_avoid_U_segs`, `W'_avoid_U_M_par_hits`, `sym_model_disj_own_caps`, `sym_transverse_U_caps`, `sym_transverse_sym`, `sym_pair_fill_U`, `sym_pair_fill_sym`.
3. **Critical Scale-Budget Finding on `W_small_fine` / `W_small_doubleFine` (`CLAUDE_LEAD_MSG_05.md` §2)**:
   - `04H2_CleanCrossWhitney4D.lean` (`hΨ'_small`, line 1951) calls `swarmW04E_small_of_range A W.small ...` (`SwarmWhitney04E9_WhitneyFamily4D.lean:69`), whose actual inputs are `W.small` at `p1aPreparedDiscWhitneyRadius δ = chainControlRadius (p1aFineStage3Radius δ) 3` and `A.F`/`A.G` at `p1aPreparedCassonRadius δ` (`≤ chainControlRadius (p1aPreparedDiscWhitneyRadius δ) 3`).
   - That exact star union **already satisfies `HasControlDiameter r (p1aFineStage3Radius δ)`**, and `p1aFineStage3Radius δ ≤ chainControlRadius (chainControlRadius δ 3) 3 ≤ chainControlRadius δ 3` (`p1aFineStage3Radius_le_pipe`). `04H2` merely weakened the conclusion to `δ = stage4PieceRadius_A3 η_fill`.
   - **NO rebuild of `A` at a finer input radius is required!** Exposing `p1aFineStage3Radius δ` on `W₀` in the base fixes both `W_small_fine` and `W_small_doubleFine` at the existing input scale.
4. **Linear Pipeline Recommendation (Merge-Once Spec)**:
   - Because R3 builds `m2.sym` and chooses `m2.ε_sym` inside M2, placing the 5 `M_par` transversality/interior/scale fields in `M1` allows M2 to choose `m2.ε_sym` small enough to discharge `sym_transverse_U_caps`, `sym_transverse_sym`, `sym_pair_fill_U`, `sym_pair_fill_sym`, and `sym_model_disj_own_caps` internally — keeping the final spec strictly linear (`BASE → M1 → M2 → M3 → M4`) without any `ε_max` ping-pong between M2 and M3.

---

## 2. Complete Field-by-Field Audit of `SwarmV5TubedCapsPackage m2.S3'` (All 30 Fields)

| # | Field | Source in R3 (`base`/`pre`/`m2`) | Missing? | Earliest Stage (`BASE`/`M1`/`M2`) | Already proved in `Part6A3`? |
| :-: | :--- | :--- | :--- | :--- | :--- |
| 1 | `capA` | `base.U.meridianA_tubed{,_bij,_clear}`, `m2.W'.disjoint_K`, `pre.env_avoid_obs`, `m2.cap_whitney_hit_lt_half`, `m2.cap_whitney_transverse`, `m2.sym.regular`; `open_disj_bdy` proved in skeleton | **Yes** (guiding-arc/triple-pt clearance: `U_g_disj_charts`, `cap_avoid_W'_dp`, `W'_avoid_U_segs`, `hW'_band_self_avoid`, `hW'_bodyDisc_eq`) | `BASE` (`U_g_disj_charts`), `M2` (others) | `U_g_disj_charts`: **Yes** (`T.g_clear_disj_charts`); `hW'_band_self_avoid`: **Yes** (`Part2B1`); others: M2 GP (`Part2B2`) |
| 2 | `capB` | Same as `capA` for B | **Yes** (same as `capA`) | `BASE` / `M2` | Same as `capA` |
| 3 | `capA_int_disj_core` | `base.U.meridianA_tubed_int_disj_core`, `pre.env_avoid_orig_body_punc`, `m2.hW'_foreign_bodyPunc` | **Yes** (own `body k ∪ punc k` arc avoidance: `U_g_disj_charts`, `hW'_bodyDisc_eq`) | `BASE` (`U_g_disj_charts`), `M2` (`hW'_bodyDisc_eq`) | `U_g_disj_charts`: **Yes** (`T.g_clear_disj_charts`); `hW'_bodyDisc_eq`: M2 (`Part2B`) |
| 4 | `capB_int_disj_core` | Same as `capA_int_disj_core` for B | **Yes** (same as #3) | `BASE` / `M2` | Same as #3 |
| 5 | `transverse_small` | `base.U.transverse_small` (only `δ`), `pre.env_small` (only `chain3 δ`), `m2.hW'_small` (only `δ`) — **0 headroom left for M3!** | **Yes** (`U_small_fine`, `W_small_doubleFine`, `env_small_doubleFine`, `hW'_env_small_fine`) | `BASE` (`U_small_fine`, `W_small_doubleFine`), `M1` (`env_small_doubleFine`), `M2` (`hW'_env_small_fine`) | `U_small_fine` & `env_small_doubleFine`: **Yes** (`T.env_small` at `p1aFineStage3Radius`); `W_small_doubleFine`: **No** (expose from `04H2`); `hW'_env_small_fine`: M2 star union |
| 6 | `transverse_lf` | `base.U.transverse_lf`, `m2.hW'_lf`, `pre.env_lf` + compactness (proved via `swarmW13_locallyFinite_starUnion`) | **No** | — (already in R3) | N/A (already in R3) |
| 7 | `meridianA_raw` | `base.U.meridianA_raw` (defeq on `m2.S3'`) | **No** | — (`BASE`) | Yes (`T.M_raw`) |
| 8 | `meridianB_raw` | `base.U.meridianB_raw` (defeq on `m2.S3'`) | **No** | — (`BASE`) | Yes (`T.M_raw`) |
| 9 | `meridianA_raw_core_eq` | `base.U.meridianA_raw_core_eq` (defeq) | **No** | — (`BASE`) | Yes (`T.raw_core_eq`) |
| 10 | `meridianB_raw_core_eq` | `base.U.meridianB_raw_core_eq` (defeq) | **No** | — (`BASE`) | Yes (`T.raw_core_eq`) |
| 11 | `meridianA_tubed` | `base.U.meridianA_tubed` (defeq) | **No** | — (`BASE`) | Yes (`T.M_tubed (_, 0)`) |
| 12 | `meridianB_tubed` | `base.U.meridianB_tubed` (defeq) | **No** | — (`BASE`) | Yes (`T.M_tubed (_, 1)`) |
| 13 | `meridianA_dual_tube` | `base.U.{offA,gA,offA_ne,gA_core_rng,meridianA_dual_prep}` (defeq) | **No** | — (`BASE`) | Yes (`T.prep (_, 0)`) |
| 14 | `meridianB_dual_tube` | `base.U.{offB,gB,offB_ne,gB_core_rng,meridianB_dual_prep}` (defeq) | **No** | — (`BASE`) | Yes (`T.prep (_, 1)`) |
| 15 | `meridianA_tubed_clear` | `base.U.meridianA_tubed_clear` (defeq) | **No** | — (`BASE`) | Yes (`T.clear_obs (_, 0)`) |
| 16 | `meridianB_tubed_clear` | `base.U.meridianB_tubed_clear` (defeq) | **No** | — (`BASE`) | Yes (`T.clear_obs (_, 1)`) |
| 17 | `capA_outer_eq` | `base.U.meridianA_tubed_outer_eq` + `m2.cap_whitney_hit_lt_half` (`m2.hW'_outer_meridian_disj`) | **No** | — (already in R3) | Yes (`T.outer_eq_316`) |
| 18 | `capB_outer_eq` | `base.U.meridianB_tubed_outer_eq` + `m2.cap_whitney_hit_lt_half` | **No** | — (already in R3) | Yes (`T.outer_eq_316`) |
| 19 | `added` | `base.U.added k b ∪ pipeSet k b ∪ ⋃_{l ∈ hitIdx k b} range (m2.sym l).sphere.framing` | **No** | — (constructed in M3) | `T.mer_added` (base part) |
| 20 | `cap_cases` | `base.U.cap_cases` + M3.1 `D_cap_cases` | **No** | — (already in R3 + M3.1) | `T.mer_cap_cases` (base part) |
| 21 | `added_foreign_body` | `base.U.added_foreign_body`, `pre.env_avoid_orig_body_punc`, `m2.hW'_foreign_bodyPunc` | **Yes** (`l = m` pipe avoidance of own `body m`: `U_g_disj_charts`, `hW'_bodyDisc_eq`) | `BASE` (`U_g_disj_charts`), `M2` (`hW'_bodyDisc_eq`) | `U_g_disj_charts`: **Yes** (`T.g_clear_disj_charts`); `hW'_bodyDisc_eq`: M2 |
| 22 | `added_puncture` | `base.U.added_puncture`, `pre.env_avoid_orig_body_punc`, `m2.hW'_foreign_bodyPunc` | **Yes** (`l = m` pipe avoidance of own `punc m`: `U_g_disj_charts`, `hW'_bodyDisc_eq`) | `BASE` (`U_g_disj_charts`), `M2` (`hW'_bodyDisc_eq`) | Same as #21 |
| 23 | `added_outer_meridian` | `base.U.added_outer_meridian`, `pre.env_avoid_outer_meridian`, `m2.hW'_outer_meridian_disj` | **No** | — (already in R3) | Yes (`T.mer_added_outer_meridian`, `T.symMer_disj_outer_rawMer`, `aux.framing_disj_outer_rawMer`) |
| 24 | `capA_whitney_clear` (`final_cap_whitney_clear`) | `m2.cap_whitney_transverse`, `m2.sym_hit_unique`, `m2.sym_off_diag` | **Yes** (`cap_avoid_W'_dp`, `W'_avoid_U_segs` for clean disjoint excision & dp-avoiding guiding arcs) | `M2` | No (M2 GP on pushed `W'`) |
| 25 | `capB_whitney_clear` (`final_cap_whitney_clear`) | Same as #24 for B | **Yes** (same as #24) | `M2` | No (M2 GP on pushed `W'`) |
| 26 | `capA_collar_clear` | `base.U.meridianA_tubed_collar_clear`, `pre.env_avoid_collar`, `m2.hW'_foreign_collar`, `m2.hW'_central_collar` (only covers `[1/2,1]`, NOT `[1/4,1/2]`!) | **Yes** (`hW'_band_self_avoid`, to exclude `outerCollar l '' [1/4,1/2]` on interior `{‖x‖ < bandStart l}`) | `M2` | Already proved in `Part2B1` (`hW₁_band_self_avoid`)! |
| 27 | `capB_collar_clear` | Same as #26 for B | **Yes** (`hW'_band_self_avoid`) | `M2` | Already proved in `Part2B1` (`hW₁_band_self_avoid`)! |
| 28 | `cap_transverse` | `base.U.cap_transverse`, `pre.U_cap_avoid_chart`, `pre.C_par_pw`, `pre.sym_cap_avoid_foreign_chart` | **Yes** (`U_transverse_M_par`, `M_par_transverse`, `U_M_par_hit_interior`, `M_par_hit_interior`, `W'_avoid_U_M_par_hits`, `sym_model_disj_own_caps`, `sym_transverse_U_caps`, `sym_transverse_sym`) | `M1` (first 4), `M2` (last 4) | First 4: **Yes** (`T.four_transverse`, `T.only_in_ne`, `T.only_in_self`); `sym_model_disj_own_caps`: **Yes** (`aux.model_disj_own_caps`); `sym_transverse_*`: follows from M1 fields for small `m2.ε_sym` |
| 29 | `distinct_pair_fill` | `base.U.distinct_pair_fill` (`U`–`U` only) | **Yes** (`W'_avoid_U_segs`, `W'_avoid_U_M_par_hits`, `sym_pair_fill_U`, `sym_pair_fill_sym` + M1 fields above) | `M1` (base `M_par`), `M2` (`W'_avoid_U_segs`, `W'_avoid_U_M_par_hits`, `sym_pair_fill_*`) | `Part6A3` already proves 4-family `T.distinct_pair_fill`; `sym_pair_fill_*` follows by local ±-sheet ribbon cancellation for small `m2.ε_sym` |
| 30 | `self_pair_fill` | `base.U.self_pair_fill` (`U`–`U` only) | **Yes** (same as #29) | `M1` / `M2` | `Part6A3` already proves 4-family `T.self_pair_fill`; `sym_pair_fill_*` follows by local ±-sheet ribbon cancellation for small `m2.ε_sym` |

---

## 3. Earliest-Stage Audit of All Missing Fields & Misplaced R3 Fields

### 3A. Missing M3 Inputs Partitioned by Earliest Stage (Enforced by Lean Types)

| Earliest Stage | Structure in Skeleton | Missing Fields | Already Proved In |
| :--- | :--- | :--- | :--- |
| **`BASE`** (3) | `SwarmV5M3MissingBase base` | `U_small_fine`, `W_small_doubleFine`, `U_g_disj_charts` | `U_small_fine`, `U_g_disj_charts`: **`Part6A3`** (`T.env_small`, `T.g_clear_disj_charts`); `W_small_doubleFine`: expose `p1aFineStage3Radius` from `04H2`'s existing `swarmW04E_small_of_range` (no `A` rebuild!) |
| **`M1`** (5) | `SwarmV5M3MissingM1 base pre` | `env_small_doubleFine`, `U_transverse_M_par`, `M_par_transverse`, `U_M_par_hit_interior`, `M_par_hit_interior` | **ALL 5 ALREADY PROVED IN `Part6A3`** (`T.env_small`, `T.four_transverse`, `T.only_in_ne`, `T.only_in_self`)! |
| **`M2`** (11) | `SwarmV5M3MissingM2 base pre m2` | `hW'_env_small_fine`, `hW'_band_self_avoid`, `hW'_bodyDisc_eq`, `cap_avoid_W'_dp`, `W'_avoid_U_segs`, `W'_avoid_U_M_par_hits`, `sym_model_disj_own_caps`, `sym_transverse_U_caps`, `sym_transverse_sym`, `sym_pair_fill_U`, `sym_pair_fill_sym` | `hW'_band_self_avoid`: **`Part2B1`**; `sym_model_disj_own_caps`: **`Part6A3`** (`aux.model_disj_own_caps`); `hW'_env_small_fine`: M2 star union; `hW'_bodyDisc_eq`, `cap_avoid_W'_dp`, `W'_avoid_U_segs`, `W'_avoid_U_M_par_hits`: M2 (`Part2B`); `sym_transverse_*`, `sym_pair_fill_*`: M2 small-`ε_sym` stability + local ±-sheet ribbon cancellation from M1's 5 fields |

### 3B. Existing R3 Fields Violating the Earliest-Stage Rule (`CLAUDE_LEAD_MSG_05.md` §2)

All 4 fields flagged in `CLAUDE_LEAD_MSG_05.md` §2 inside `SwarmW13M1PreSymFamily base` mention ONLY `base` (zero fields of `pre`) and must move to `BASE` in the unified final spec:
1. `W_small_fine` → **(b) Move to `BASE` (strengthened to `W_small_doubleFine`)**: NOT provable from `SwarmV5PreparedBase_R2`'s current `C.small` (which only exposes `stage4PieceRadius_A3`), **but** `04H2`'s `swarmW04E_small_of_range` already gives `p1aFineStage3Radius (stage4PieceRadius_A3 η_fill) ≤ chain3(chain3 δ)` with NO input-radius rebuild of `A`!
2. `W_self_band_clear` → **(b) Move to `BASE`**: `BandWhitney4D` / `Part6A1` already proves `hCore_eq_collar` internally during `swarmW09C_exists_stage3BundleWithQNF`, giving `W_self_band_clear` in 3 lines when exposed on `BASE` (`base.B.S3.band_regular_injective` alone skips `p.2 = q.2 = 0`).
3. `W_outer_clear` → **(b) Move to `BASE`**: `BandWhitney4D` / `Part6A1` already proves `setup.hFor_disj` internally, giving `W_outer_clear` directly when exposed on `BASE`.
4. `U_cap_avoid_whitney_band` → **(b) Move to `BASE` (already proved in `Part6A3`)**: `SwarmW12UncondMeridianTubing` does not constrain `U.gA/gB` against `{7/16 ≤ ‖p.1‖ < 1/2}` (formal `IsEmpty` obstruction proved in `SwarmV5Seal_03A`), whereas `Part6A3` (`T.g_clear_disj_whitney_band` + `T.imgBall_whitney_clear` + `B.hmer{A,B}_raw_disj_whitney`) already proves it unconditionally!

*(All other fields of `SwarmW13M1PreSymFamily` genuinely reference `pre`, and all fields of `SwarmW13M2PushedWhitney` genuinely reference `m2`.)*

---

## 4. Exact SHA-256 & Verbatim `gate_file.sh` Logs

- **File**: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5M3Skel_01_TopDownSkeleton4D.lean` (`492` lines)
- **SHA-256**: `6b320eb5af6bab85d4b7383d83ba4b232ed972e6853182119b8805d9dac3a53f`

### Verbatim `gate_file.sh` Log — `swarmV5M3Skel_m3_of_sublemmas`

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5M3Skel_01_TopDownSkeleton4D.lean 23:12:14Z sha256=6b320eb5af6bab85d4b7383d83ba4b232ed972e6853182119b8805d9dac3a53f
WALK root=Poincare4DModern.Core.swarmV5M3Skel_m3_of_sublemmas visited=52207
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarmV5M3Skel_m3_of_sublemmas : Poincare4DModern.Core.SwarmV5M3MissingInputsHyp →
  Poincare4DModern.Core.SwarmV5M3SublemmasHyp → Poincare4DModern.Core.SwarmW13M3Hyp
exit=0 23:12:23Z
```

### Verbatim `gate_file.sh` Log — `swarmV5M3Skel_m4_p1aWhitneyCompletionHyp_v5_canon`

```text
== gate_file Poincare4DModern/Core/BKKPR15_16Stage4_SwarmV5M3Skel_01_TopDownSkeleton4D.lean 23:12:30Z sha256=6b320eb5af6bab85d4b7383d83ba4b232ed972e6853182119b8805d9dac3a53f
WALK root=Poincare4DModern.Core.swarmV5M3Skel_m4_p1aWhitneyCompletionHyp_v5_canon visited=59427
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.swarmV5M3Skel_m4_p1aWhitneyCompletionHyp_v5_canon : Poincare4DModern.Core.SwarmW13M1PreHyp →
  Poincare4DModern.Core.SwarmW13M2Hyp →
    Poincare4DModern.Core.SwarmV5M3MissingInputsHyp →
      Poincare4DModern.Core.SwarmV5M3SublemmasHyp → Poincare4DModern.Core.P1AWhitneyCompletionHyp_v5_canon
exit=0 23:12:41Z
```
