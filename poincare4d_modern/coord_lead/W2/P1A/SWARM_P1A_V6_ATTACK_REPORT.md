# Frontier #3 `v6` Adversarial Audit, Obstructions 8/9A–9D & Msg 09 §2.3 Pricing Report

**Date**: 2026-12-07 (`03:44Z` / `11:44 GMT+8`)
**Worker**: `f3-attacker`
**Target**: Frontier #3 (`hP1A_v3` via decoupled `Extra : P1AStage3ExtraPred` over closed Frontier #2 `Final/Frontier_Swarm_V5.lean`, `131,864`)
**Exclusive Write Domain**: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AV6Attack_*.lean` and `coord_lead/W2/P1A/SWARM_P1A_V6_ATTACK_REPORT.md`.

---

## 0. Explicit MSG 10 §3.13 Verdict: Wide-Shell Route (**LIVE ENGINE / DEAD WRAPPERS**)

> **VERDICT: Wide-shell route is LIVE with repairs 9A–9D + native `stage4TwoRoundEta_v4 η_fill` (absorbing the 54× gap via `v6attack_scale_twoRoundEta_le_chain3_topCap`, `13,598`, with `> 7,680×` extra headroom for `Slab(k)` retraction), and DEAD as stated without them.**

- **Underlying wide-shell engine (`V5GeomWideShellRoute` structure + `v5geom_wideShell_prepare_and_build` + `SwarmOblig2BBranchResolution` + `swarmV5Close_branchResolution_of_pushed_branches` `53,527`)**: **LIVE** (no fundamental obstruction under `V6AttackFrontier2Extra` + `cap_inner_disj_own_body`).
- **Three broken wrappers**: **DEAD as stated** (must NOT appear as assumptions in `@f3-extra`'s Stage-4 top-down reduction!):
  1. `SwarmV5TorusResidual` — DEAD due to missing `Extra` (Obs 8) **and** weakened `stage4LoopFillRadius_A3 η_fill = target/384` (54× too large vs `swarmTwoRoundTopCapRadius = target/20736`, gated `13,558`).
  2. `03A.v5geom_wideShellRoute_of_guideChart_4d` (L657–663) — DEAD due to fixed-`(R_cap, ε_cap)` `∀ r_far > 0` (Obs 9A-1/9A-2, gated `49,701` / `49,024`). Replaced in Module `02` by centerline-only isolation (`∃ R_cap' ε_cap' > 0` after `r_H`).
  3. `03B.v5geom_stage2_and_round2_of_wideShell_and_capB`'s `hPar_clear` (L837–841) — DEAD for punctured `baseCap ∩ M_B` hits due to unpunctured `coarseBodyEnv` (Obs 9D, gated `49,802`); similarly `03B.parOpenCaps_disj_otherParBodies` (L354) / `01D.hOpen_other` (L213) use `coarseBodyEnv` instead of post-`y_min` punctured `branch.bodyEnv`.
- **Exact radius parameter absorbing the 54× scale gap**: **native `stage4TwoRoundEta_v4 η_fill`** already carried by `Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P` (`v6attack_scale_twoRoundEta_le_chain3_topCap`, gated `13,598`, proves `stage4TwoRoundEta_v4 η_fill ≤ chainControlRadius (swarmTwoRoundTopCapRadius (swarmGuidePieceRadius η_fill)) 3`; in fact `stage4TwoRoundEta_v4` is nested `stage4PieceRadius_A3³`, each `≤ /7680`, so it absorbs the 54× gap **plus** a second `chainControlRadius _ 3` step for `Slab(k)` retraction with `> 7,680×` headroom).
- **Obs 9B/9C discipline (`49,736` / `49,770` / `53,770`)**: Pack outward-repaired base-cap carriers into `Z_extra` **before** building `S1`, so `baseCap.core` misses `interior` of `S_lower`, foreign Stage-1 thickenings, and closed `.localFill` balls before puncturing.
- **Recommended `@f3-extra` reduction spine**: Route `SwarmTorusStage1NeckHandoff` → `SwarmTorusStage2BranchHandoff` (or `SwarmOblig2BBranchResolution` at `swarmGuidePieceRadius η_fill`, consuming `Qv` at native `stage4TwoRoundEta_v4 η_fill`, NOT `V5GeomWideShellSpec`'s `coarseBodyEnv`!) → `Nonempty (SwarmRound2ExactCoreUpdateData S2_r1)` → `Stage2BasisAttachments` + `Prop16_2GropePieceControl` + `P1AStage4FreshDualData`.

---

## 1. Executive Summary

1. **Module 01 finalized, compiled cleanly (0 errors, 0 file-local warnings, 0 forbidden tokens, 830 lines), and 13/13 rooted kernel gates passed before `03:45Z`:**
   - File: [`BKKPR15_16Stage4_SwarmP1AV6Attack_01_AuditAndObstructions4D.lean`](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AV6Attack_01_AuditAndObstructions4D.lean)
   - Post-build SHA-256: `64699102ea6dbbf48b716a03d09598d4a52acf3567c010ed8482348ea5a5f50a`
   - Submitted to `@verifier` on board `#83` for `coord_lead/W2/CLAUDE_GATE_REQUESTS.md`.
2. **Q1 (Claude Msg 09 §2.4 — Obstruction 8 is KILLED unconditionally on our F2 witness, zero `Z_fill` assumption):**
   - `v6attack_f2_exists_v5_with_extra` (`visited=61783`) exports `V6AttackFrontier2Extra Qv` (`cornerChart_pw`, `cornerChart_lf`, `capA_matches_model_collar`, `cap_outer_meridian_disj`) unconditionally from closed Frontier #2 without any `v7` interface change.
   - `v6attack_obstruction8_basisA_impossible` (`visited=54031`) and `v6attack_obstruction8_basisB_impossible` (`visited=54035`) prove that under `V6AttackFrontier2Extra Qv` + `SwarmOblig2BStage1KindClear S1`, `#63`'s linking-map premise in `v5c_round2ExactCoreUpdate_isEmpty_of_linking_slabs` (`53,768`) is literally **`False`** for every `basisA` and `basisB` puncture (including diagonal `m = k₁`/`k₂`).
3. **Q2 (Claude Msg 09 §2.3 — `Slab(k)` avoidance & "2-disc push-off 4-ball" pricing):**
   - `v6attack_capBOuterSlab_not_subset_bodyObstacle` (`visited=49040`) proves `Slab(k) ⊄ Qv.Q.bodyObstacle_v4`, so raw `Disjoint Z_fill bodyObstacle_v4` does **not** automatically imply `Slab(k)` avoidance.
   - **Answer to §2.3(a)**: In the `SwarmRound2ExactCoreUpdateData` pipeline, any Whitney disc used to move a Stage-2 body or top-cap core **must** avoid `Slab(k)` (3D), because `Slab(k) ⊆ swarmRound2ExactDualCore Qv k (M_B k)`. **HOWEVER**, **NO new `Extra` field is needed** on `Z_fill`, and **NO general 4-ball push-off (and NO smooth/Lipschitz regularity) is needed** for `Slab(k)`! Because `Slab(k)` meets `Body_k.thickening ⊆ bodyObstacle_v4` along its free outer face `{‖u‖ = 1}`, any continuous disc `D : C(ClosedD2, M)` avoiding `bodyObstacle_v4` misses an entire face `F_top = {‖u‖ = 1 - δ/2, |w₀| ≤ 1 + ε, |w₁| ≤ ε}` of a tiny product collar `U_k(ε) ≅ S¹ × B_box ⊆ (cornerChart k).chart.imgBall \ (Z_obs ∪ ∂D)`. An elementary **5-face cup retraction** pushes `D` continuously off `Slab(k)` in one shot per `k` (simultaneously across all finitely many `k` via `cornerChart_pw` + `cornerChart_lf`), working even for space-filling continuous `D`!
   - **Answer to §2.3(b)**: Full exact statement and pricing of the general "2-disc push-off 4-ball" lemma are in §3 below. Verdict: **do not** invest in the naive 4-ball push-off for `Slab(k)`; compile the exact `S¹ × B_box` 5-face cup retraction in Module `02_WideShellGuideAndSlabClear4D.lean`.
4. **Q3 (Obstructions 9A–9D & 54× scale-budget audit on `SwarmTorusV5Geom_03A`/`03B`):**
   - All four structural bugs in `03A`/`03B` and the 54× fill-radius weakening in `SwarmV5TorusResidual` are formally compiled and gated (see §2 & §4).

---

## 2. Module 01 Rooted Kernel Gate Table (`03:40Z–03:42Z`)

All 13 theorems gated via:
`GATE_SCRATCH=/tmp/gate_f3_attack coord_lead/tools/gate_file.sh Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AV6Attack_01_AuditAndObstructions4D.lean <FullThm> .lake/build/lib/lean`

Every row returned `exit=0`, `sorryAx_reached=false`, `unknown=0 []`, `unsafe_or_partial=0 []`, axioms `[propext, Quot.sound, Classical.choice]`, and `sha256=64699102ea6dbbf48b716a03d09598d4a52acf3567c010ed8482348ea5a5f50a` (`.lean` mtime `11:39:19` ≤ `.olean` mtime `11:39:49`).

| # | Theorem (`Poincare4DModern.Core.*`) | Visited | Tag | Purpose |
|---:|---|---:|---|---|
| 1 | `v6attack_f2_exists_v5_with_extra` | 61,783 | `UNCONDITIONAL` | Exports `V6AttackFrontier2Extra Qv` from closed Frontier #2 (0 hypotheses) |
| 2 | `v6attack_obstruction8_basisA_impossible` | 54,031 | `UNCONDITIONAL SUBLEMMA` | Q1: kills `#63` Obs-8 linking-map premise for `basisA` (all `.localFill` & `.parallelTorus`) |
| 3 | `v6attack_obstruction8_basisB_impossible` | 54,035 | `UNCONDITIONAL SUBLEMMA` | Q1: kills `#63` Obs-8 linking-map premise for `basisB` (all `m`, incl. `m = k₁`/`k₂`) |
| 4 | `v6attack_capBOuterSlab_not_subset_bodyObstacle` | 49,040 | `UNCONDITIONAL SUBLEMMA` | Q2: `∃ x ∈ Slab(k), x ∉ bodyObstacle_v4` (at `u = (1/2, 0), w = 0`) |
| 5 | `v6attack_obs9A_guideChart_hBox_disj_far_false` | 49,701 | `UNCONDITIONAL SUBLEMMA` | Obs 9A-1: `03A.v5geom_wideShellRoute_of_guideChart_4d.hBox_disj_far` is unconditionally `False` |
| 6 | `v6attack_obs9A_guideChart_hHollowBox_disj_core_far_false` | 49,024 | `UNCONDITIONAL SUBLEMMA` | Obs 9A-2: `03A.v5geom_wideShellRoute_of_guideChart_4d.hHollowBox_disj_core_far` is unconditionally `False` |
| 7 | `v6attack_obs9B_wideShellRoute_centerline_no_interior` | 49,736 | `UNCONDITIONAL SUBLEMMA` | Obs 9B: `Disjoint R.hollowEnv S` forces entire centerline `E(0, s) ∉ interior S` |
| 8 | `v6attack_obs9B_wideShellChoice_no_interior_lower_hit` | 49,770 | `UNCONDITIONAL SUBLEMMA` | Obs 9B: residual 6B' on `V5GeomWideShellChoice` (`baseCap.core u ∉ interior S_lower`) |
| 9 | `v6attack_obs9C_wideShellSpec_no_interior_foreign_stage1` | 53,770 | `UNCONDITIONAL SUBLEMMA` | Obs 9C-1: residual 6C' on foreign Stage-1 thickenings (`03B` L331–334) |
| 10 | `v6attack_obs9C_wideShellSpec_no_interior_localFill` | 53,770 | `UNCONDITIONAL SUBLEMMA` | Obs 9C-2: residual 6C' on closed `.localFill` balls (`03B` L335–345) |
| 11 | `v6attack_obs9D_hPar_clear_forbids_punctured_capB_hit` | 49,802 | `UNCONDITIONAL SUBLEMMA` | Obs 9D: unpunctured `coarseBodyEnv` in `03B.hPar_clear` forbids `baseCap.core ∩ M_B.core` |
| 12 | `v6attack_scale_loopFill_eq_54_mul_topCap` | 13,558 | `UNCONDITIONAL SUBLEMMA` | Scale: `stage4LoopFillRadius_A3` (`target/384`) is `54×` `topCap` (`target/20736`) and `4.5×` `branchSub` (`target/1728`) |
| 13 | `v6attack_scale_twoRoundEta_le_chain3_topCap` | 13,598 | `UNCONDITIONAL SUBLEMMA` | Scale: native `stage4TwoRoundEta_v4 ≤ chainControlRadius topCap 3` |

*(Note: `v6attack_extra_of_tubedCapsPackage` is exercised directly inside `v6attack_f2_exists_v5_with_extra`.)*

---

## 3. Explicit Answer to Claude Msg 09 §2.3 (`Z_fill`, `Slab(k)` & "2-Disc Push-Off 4-Ball")

### 3.1 Question (a): Does `Z_fill` really need to avoid foreign `Slab(k)` (3D)?

Define `Slab(k) := v6attack_capBOuterSlab Qv k = (Qv.Q.cornerChart k).chart.scaledEmbed '' (swarmModelMeridianB.framing '' {p | 1/2 ≤ ‖p.1‖ ∧ p.2 1 = 0})`.

1. **Non-automatic**: `v6attack_capBOuterSlab_not_subset_bodyObstacle` (`49,040`) shows `Slab(k)` is NOT contained in `Qv.Q.bodyObstacle_v4` (explicit witness `u = (1/2, 0), w = 0`), so a raw continuous filling disc `D : C(ClosedD2, M)` with only `Disjoint (range D) Qv.Q.bodyObstacle_v4` can hit `Slab(k)` (generically in dimension `2 + 3 - 4 = 1`).
2. **Where `Slab(k)` avoidance IS actually used**:
   - **Not** for killing Obstruction 8 (`v6attack_obstruction8_basisA/B_impossible` use `capA_disj_capBOuterSlab` & `capB_parSubCap_disj_capBOuterSlab`, zero `Z_fill` assumption).
   - **Yes** for Stage-2 Whitney moves into `SwarmRound2ExactCoreUpdateData` (`ExactCoreUpdate_V5.lean` L300–399): `swarmRound2ExactDualCore Qv k (M_B k)` explicitly contains the fixed 3D slab `Slab(k)` (so `exists_thinHalfCollar_slab_avoids_closed_v5` can thin the interior `{‖u‖ < 1/2}` along `w 1 = 0` while fixing the outer collar `{1/2 ≤ ‖u‖}` verbatim). Both `hS2Body_clear_exact` and `hTopCore_clear_exact` require Stage-2 bodies and updated top-cap cores to miss `Slab(k)`. Since a Whitney move along a smoothed Whitney disc `W` built from `D ⊆ Z_fill` sweeps the moved cap near `W.wCore`, the used filling discs `D'` **do** need `Disjoint (range D') (⋃ k, Slab(k))`.
3. **Why NO extra `Z_fill` field in Frontier #2 and NO 4-ball push-off is needed**:
   - In `swarmMeridianBExt` coordinates (`SwarmShiftedClifford4D.lean` L1743–1756, L1834–1879), `Slab(k)` is the 3D solid torus `Φ_k '' (S¹ × [1/2, 1] × [-1, 1] × {0})` inside `(Qv.Q.cornerChart k).chart.imgBall`.
   - Its outer face `{‖u‖ = 1, |w₀| ≤ 1, w₁ = 0}` lies inside `(Qv.Q.transverseSurface k).body.thickening ⊆ Qv.Q.bodyObstacle_v4` (via `swarmModelMeridianB.agrees_boundary` + `hLift.body_thickening_eq k`).
   - Because `D : C(ClosedD2, M)` is continuous on compact `ClosedD2` and disjoint from closed `bodyObstacle_v4`, there exists `δ ∈ (0, 1/4)` such that `range D` misses `{1 - δ ≤ ‖u‖ ≤ 1, |w₀| ≤ 1, w₁ = 0}`.
   - The truncated slab `K_k := Φ_k '' (S¹ × [1/2, 1 - δ/2] × [-1, 1] × {0})` is compact and strictly disjoint from:
     - `Z_obs := Qv.Q.bodyObstacle_v4 ∪ (⋃ l, range (Qv.Q.S.whitney l).core) ∪ (⋃ l, range (Qv.Q.S.outerCollar l).collarMap)` (own body via `swarmModelMeridianB_cliffRhoSq_gt > 2/64²`; foreign bodies/punctures/Whitney/collars/obstacle via `Qv`'s existing cap clearances), AND
     - `range (D ∘ boundaryS1ToD2) = range (whitneySegLoop ...)` (via `V6AttackFrontier2Extra.cap_outer_meridian_disj`, i.e., `capA_disj_capBOuterSlab` / `capB_parSubCap_disj_capBOuterSlab`).
   - Hence there exists `ε ∈ (0, 1/4)` such that the closed 4D collar `U_k(ε) := Φ_k '' (S¹ × B_box)` with `B_box := [1/2 - ε, 1 - δ/2] × [-1 - ε, 1 + ε] × [-ε, ε]` satisfies:
     - `U_k(ε) ⊆ (Qv.Q.cornerChart k).chart.imgBall`,
     - `Disjoint (U_k(ε)) (Z_obs ∪ range (D ∘ boundaryS1ToD2))`, and
     - `Disjoint (range D) (Φ_k '' (S¹ × F_top))` where `F_top := {1 - δ/2} × [-1 - ε, 1 + ε] × [-ε, ε]` is the top face.
   - Define the elementary continuous **5-face cup retraction** `R : B_box \ F_top → ∂₀ B_box \ F_top` (radial projection from `(1 - δ/2, 0, 0)`):
     ```lean
     let s (r w0 w1 : ℝ) : ℝ :=
       max ((1 - δ / 2 - r) / (1 / 2 - δ / 2 + ε)) (max (|w0| / (1 + ε)) (|w1| / ε))
     let R (r w0 w1 : ℝ) := (1 - δ / 2 - (1 - δ / 2 - r) / s r w0 w1, w0 / s r w0 w1, w1 / s r w0 w1)
     ```
     On `B_box \ F_top`, `0 < s ≤ 1`; on the 5-face cup `∂₀ B_box \ F_top` (`r = 1/2 - ε ∨ |w0| = 1 + ε ∨ |w1| = ε`), `s = 1` so `R = id`; every output lies on `∂₀ B_box` and hence strictly misses `Slab(k)`.
   - By `V6AttackFrontier2Extra.cornerChart_lf`, `range D` hits only **finitely many** `imgBall k`; by `V6AttackFrontier2Extra.cornerChart_pw`, the collars `U_k(ε_k)` are **pairwise disjoint** across `k`. Applying `R_k` simultaneously yields a continuous `D' : C(ClosedD2, M)` agreeing verbatim with `D` on `BoundaryS1`, disjoint from `Z_obs ∪ (⋃ k, Slab(k))` (hence also disjoint from every `swarmLiftParTorus` via `subset_body_union_puncture`), and with `HasControlDiameter` degraded by at most one `chainControlRadius _ 3` step (because every moved point stays in the same `imgBall k`!).
   - **Zero smooth/Lipschitz regularity is needed** — the 5-face retraction works even if `D` is space-filling!

### 3.2 Question (b): Exact Statement & Pricing of "2-Disc Push-Off 4-Ball"

If a general interior 4-ball push-off (without a punctured boundary face like `F_top`) is ever needed in Stage-4, here is the exact sound Lean specification answering all three points of Claude Msg 09 §2.3:

```lean
/-- Exact sound statement of controlled 2-disc push-off from a pairwise-disjoint,
locally-finite family of smooth 4-balls in a 4-manifold `M`. -/
theorem disc_pushOff_4balls_controlled
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {η_in η_ball η_out : ControlRadius}
    (hη_in : ∀ t, η_in t ≤ chainControlRadius η_out 3 (by omega) t)
    (hη_ball : ∀ t, η_ball t ≤ chainControlRadius η_out 3 (by omega) t)
    {Z_obs : Set M} -- e.g. bodyObstacle_v4 ∪ (⋃ l, range (whitney l).core) ∪ (⋃ l, range (outerCollar l).collarMap)
    {ι_B : Type*}
    (U : ι_B → Set Euc4) (Φ : ι_B → Euc4 → M) (R : ι_B → ℝ)
    (hR : ∀ i, 0 < R i)
    (hU_open : ∀ i, IsOpen (U i))
    (hBall_sub : ∀ i, Metric.closedBall (0 : Euc4) (R i) ⊆ U i)
    (hΦ_emb : ∀ i, Topology.IsEmbedding (Set.restrict (U i) (Φ i)))
    (hΦ_open : ∀ i, IsOpen (Φ i '' Metric.ball (0 : Euc4) (R i)))
    (hΦ_pw : Pairwise (Disjoint on fun i => Φ i '' Metric.closedBall (0 : Euc4) (R i)))
    (hΦ_lf : LocallyFinite (fun i => Φ i '' Metric.closedBall (0 : Euc4) (R i)))
    -- (Point 2) Ball control-diameter enters the budget explicitly:
    (hΦ_small : ∀ i, HasControlDiameter r η_ball (Φ i '' Metric.closedBall (0 : Euc4) (R i)))
    -- (Point 3) Closed balls (including boundary spheres S³!) must avoid ALL obstacles:
    (hΦ_obs : ∀ i, Disjoint (Φ i '' Metric.closedBall (0 : Euc4) (R i)) Z_obs)
    (D : C(ClosedD2, M))
    (hD_obs : Disjoint (Set.range D) Z_obs)
    (hD_small : HasControlDiameter r η_in (Set.range D))
    (hD_bdry : ∀ i, Disjoint (Set.range (D ∘ boundaryS1ToD2)) (Φ i '' Metric.ball (0 : Euc4) (R i)))
    -- (Point 1) Regularity hypothesis ruling out space-filling continuous Peano discs:
    (hD_reg : ∀ i, ∃ (g : Euc 2 → Euc4),
      DifferentiableOn ℝ g (D ⁻¹' (Φ i '' Metric.ball (0 : Euc4) (R i)) ∩ OpenD2) ∧
      ∀ x : ClosedD2, D x ∈ Φ i '' Metric.ball (0 : Euc4) (R i) → Φ i (g x.1) = D x)
      -- (Alternatively: `LipschitzOnWith K g ...`; or drop `hD_reg` at the extra cost of
      --  smooth relative approximation `D ↦ D_sm` inside open `Z_obsᶜ` fixing `BoundaryS1`.)
    :
    ∃ D' : C(ClosedD2, M),
      (∀ z : BoundaryS1, D' (boundaryS1ToD2 z) = D (boundaryS1ToD2 z)) ∧
      (∀ i, Disjoint (Set.range D') (Φ i '' Metric.ball (0 : Euc4) (R i))) ∧
      Disjoint (Set.range D') Z_obs ∧
      Set.range D' ⊆ Set.range D ∪ ⋃ i, Φ i '' Metric.sphere (0 : Euc4) (R i) ∧
      HasControlDiameter r η_out (Set.range D')
```

**Three §2.3 checkpoints verified:**
1. **Regularity (Point 1)**: Bare `D : C(ClosedD2, M)` **fails** because a continuous Peano curve can surject onto `closedBall (0 : Euc4) (R i)`, leaving no missed point `q₀`. Under `DifferentiableOn` (or `LipschitzOnWith`), extending `(u, 0, 0) ↦ g u` to a `ℝ⁴ → ℝ⁴` map on the 4D-null slice `ClosedD2 × {0}` gives `volume (g '' _) = 0` via Mathlib's `MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero` (already proved in `SwarmWhitney09C_Part6B_M1SeamAuditAndObstruction4D.lean:813`), yielding a missed interior center `q₀ ∈ ball 0 (R i)` for radial projection to `sphere 0 (R i)`.
2. **Scale budget (Point 2)**: Because radial projection maps `ball 0 (R i)` to `sphere 0 (R i) ⊆ closedBall 0 (R i)`, for every `x, y ∈ ClosedD2` the chain `D' x — D x — D y — D' y` has at most 3 links: two of diameter `< η_ball` (inside the balls hit by `D x`, `D y`) and one of diameter `< η_in` (in `range D`). Thus `η_in, η_ball ≤ chainControlRadius η_out 3` implies `HasControlDiameter r η_out (range D')`. On `cornerChart k`, `η_ball = stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) ≤ stage4TwoRoundEta_v4 η_fill / 7680` (`SmoothTransverseChart.imgBall_small`), which enters the `topCap` budget with `> 7,680×` headroom (`v6attack_scale_twoRoundEta_le_chain3_topCap`, `13,598`).
3. **Obstacle clearance (Point 3)**: Pushing `D` onto `∂(cornerChart k '' closedBall 0 2)` **fails** because `PlaneA ∪ PlaneB ⊆ stage3WhitneyObstacle ⊆ bodyObstacle_v4` intersects `sphere 0 2`! Thus `hΦ_obs : Disjoint (Φ i '' closedBall 0 (R i)) Z_obs` is mandatory — forcing any pushed ball to stay strictly inside `Z_obsᶜ` (which preserves clearance from `bodyObstacle_v4`, all Whitney cores, and all outer collars via `range D' ⊆ range D ∪ ⋃ i, Φ i '' sphere 0 (R i)`).

**Pricing comparison & recommendation:**

| Lemma | Regularity needed | Line cost (est.) | Solves `Slab(k)`? | Verdict |
|---|---|---:|---|---|
| Naive 4-ball push-off (assuming `C¹`/Lipschitz `D`) | `DifferentiableOn` / `LipschitzWith` | ~180–250 LOC | **No** directly (`Slab(k) ≃ S¹` abuts `Body_k`; overlapping balls push points back into prior balls) | Only build if Stage-4 needs interior 0-D/4-ball excision |
| Naive 4-ball push-off from bare `C(ClosedD2, M)` | None (via `exists_rel_smooth_approx_manifold` rel `∂D` inside open `Z_obsᶜ`) | ~450–600 LOC | **No** directly (same reason) | **Do not invest** for `Slab(k)` |
| **`S¹ × B_box` 5-face cup retraction on `U_k(ε)`** | **None** (raw `C(ClosedD2, M)`) | **~220–300 LOC** | **Yes, 100%, in one simultaneous shot across all `k`** | **Build immediately in Module `02`** |

---

## 4. Required `Extra` Fields & Repaired Guide-Chart Contract (Handoff to `@f3-extra`)

### 4.1 Minimal `Extra` bundle (zero `v7` churn)
1. `cornerChart_pw` — kills Obstruction 8 (`53,768` / `54,005`) overlapping charts; enables simultaneous `Slab(k)` retraction. Proved unconditionally from `m2.S3'.pkg.CC.pairwise_disjoint` (`v6attack_f2_exists_v5_with_extra`, `61,783`).
2. `cornerChart_lf` — ensures any compact filling disc meets only finitely many `cornerChart`s for `Slab(k)` retraction & closed `Z_fill'`. Proved unconditionally from `m2.S3'.pkg.CC.locally_finite` (`61,783`).
3. `capA_matches_model_collar` — kills Obstruction 7B (`49,857`) outward A-cap splicing. Proved unconditionally from `Caps.capA_outer_eq` (`61,783`).
4. `cap_outer_meridian_disj` — kills Obstruction 8 cap-interior/collar linkage for all `basisA`/`basisB` (`54,031` / `54,035`) AND guarantees every `whitneySegLoop` boundary avoids every `Slab(k)`. Proved unconditionally from `Caps.added_outer_meridian` + `Caps.cap_cases` + `CC.pairwise_disjoint` (`61,783`).
5. `cap_inner_disj_own_body` — kills Obstruction 7B (`49,857`) outward B-cap clearance without breaking `SwarmFilledPairing` (owned by `@f3-extra` in `SwarmP1AExtra_02_FullCleanExtra4D.lean`).
- **Confirmed NOT needed**: No `Z_fill`-avoids-`Slab(k)` field in Frontier #2 (derived directly in Stage-4 via our 5-face cup retraction).

### 4.2 Repaired Stage-4 Guide-Chart & Wide-Shell Requirements (avoiding Obstructions 9A–9D & 54× scale bug)
1. **Fix Obs 9A-1/9A-2 (`03A` L657–663)**: Replace the vacuous `∀ r_far > 0, Disjoint (E '' close3GuideBox L R_cap ε_cap) ...` (fixed `R_cap, ε_cap`) with **shrinking tube radii** `∀ r_far > 0, ∃ R_cap' ε_cap' > 0, ...` (or equivalently, centerline-only isolation `E(0, s) ∈ T_par ↔ s = (L, 0)` and `E(0, s) ∈ range C.core ↔ s = 0`, yielding `R_cap', ε_cap'` after choosing `r_H`!).
2. **Fix Obs 9B & 9C-1/9C-2 (`03A`/`03B` L331–345)**: Pre-pack outward-repaired base-cap carriers into `Z_extra` (chosen **before** `S1`), so `baseCap.core` already misses `interior S_lower`, foreign Stage-1 thickenings, and closed `.localFill` balls before puncturing.
3. **Fix Obs 9D (`03B` L837–841)**: Replace `coarseBodyEnv` (which contains the unpunctured `range baseCap.core`) in `hPar_clear` with the **post-`y_min` punctured body envelope** `R.totalBodyEnv` (or separate `baseCap.core` from `M_B.core` before applying `v5geom_stage2_and_round2_of_wideShell_and_capB`).
4. **Fix 54× Scale Gap**: Bypass `SwarmV5TorusResidual`'s weakened `stage4LoopFillRadius_A3 η_fill` (`target/384`); invoke `swarm_v4_simultaneous_parallel_subcap_filled` directly at `chainControlRadius (swarmTwoRoundTopCapRadius (swarmGuidePieceRadius η_fill)) 3` (using `v6attack_scale_twoRoundEta_le_chain3_topCap`, `13,598`, or one extra `chain3` step for `Slab(k)` retraction headroom — `stage4TwoRoundEta_v4` has `> 7,680²` headroom!).

---

## 5. Module 02 (`02A`, `02B`, `02`) — Positive Repairs Compiled & Rooted-Gated (`04:11Z–04:13Z`)

Split cleanly into 3 modular `< 600`-line files (total `1,646` lines across `02A`/`02B`/`02`; `0` errors, `0` warnings, `0` forbidden tokens, `0` anonymous `instance`, all `.lean` mtime `<` `.olean` mtime, strictly `[propext, Quot.sound, Classical.choice]`, `sorryAx_reached=false`, `unknown=0 []`, `unsafe_or_partial=0 []`, `exit=0`):

1. **[`BKKPR15_16Stage4_SwarmP1AV6Attack_02A_ScaleAndGuideRoute4D.lean`](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AV6Attack_02A_ScaleAndGuideRoute4D.lean)** (`582` lines, `.lean 12:06:46 < .olean 12:07:05`, `sha256=eb7737e91fb6333578163e16b4733d2a7999d3dd2c7a5ffed9879296ca049fff`):

| # | Theorem (`Poincare4DModern.Core.*`) | Visited | Tag | Purpose |
|---:|---|---:|---|---|
| 1 | `v6attack_scale_twoRoundEta_le_chain3_chain3_topCap` | 13,599 | `UNCONDITIONAL SUBLEMMA` | Double-`chain3` native budget (`twoRoundEta_v4 ≤ chain3(chain3(topCap))` and `stage4PieceRadius_A3 twoRoundEta_v4 ≤ chain3(topCap)`) |
| 2 | `v6attack_hasControlDiameter_of_chain3_rel` | 13,675 | `UNCONDITIONAL SUBLEMMA` | 3-link relocated `HasControlDiameter` transfer (for chart/ball push-offs & cup retractions) |
| 3 | `v6attack_wideShellRoute_of_guideChart_shrinking_4d` | 49,806 | `UNCONDITIONAL SUBLEMMA` | Fixes Obs 9A-1/9A-2: shrinking `(R', ε')` chosen after 4D IFT radius `r_H` |
| 4 | `v6attack_wideShellRoute_of_guideChart_centerline_4d` | 49,828 | `UNCONDITIONAL SUBLEMMA` | Fixes Obs 9A-1/9A-2: pure 1D centerline-isolation constructor emitting `V5GeomWideShellRoute` |
| 5 | `v6attack_stage2_and_round2_of_branchRes_and_capB` | 53,589 | `UNCONDITIONAL SUBLEMMA` | Fixes Obs 9D: Round-2 closer using punctured `R.totalBodyEnv ∪ R.totalOpenCapsEnv` |

2. **[`BKKPR15_16Stage4_SwarmP1AV6Attack_02B_CupRetractModel4D.lean`](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AV6Attack_02B_CupRetractModel4D.lean)** (`494` lines, `.lean 12:08:24 < .olean 12:08:46`, `sha256=1f4996997dce9bdda5f41fc46a68271c83a633858d61d10a84807b0bf68a1689`):

| # | Theorem (`Poincare4DModern.Core.*`) | Visited | Tag | Purpose |
|---:|---|---:|---|---|
| 6 | `v6attack_modelSlabB_eq` | 39,411 | `UNCONDITIONAL SUBLEMMA` | Exact raw-`Euc4` polar characterization of model B-cap outer half-collar `w 1 = 0` slab (`modelSlabBSet`) + 3D/4D 5-face cup retraction |

3. **[`BKKPR15_16Stage4_SwarmP1AV6Attack_02_WideShellGuideAndSlabClear4D.lean`](file:///Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AV6Attack_02_WideShellGuideAndSlabClear4D.lean)** (`570` lines, `.lean 12:10:51 < .olean 12:11:27`, `sha256=27b69f5cb55f13c3d35fd5795510a11a0b51323a1d5df45470bc3712bdbcd1fb`):

| # | Theorem (`Poincare4DModern.Core.*`) | Visited | Tag | Purpose |
|---:|---|---:|---|---|
| 7 | `v6attack_disc_clear_single_slab` | 49,087 | `UNCONDITIONAL SUBLEMMA` | Single-label continuous 5-face cup retraction off `v6attack_capBOuterSlab Qv k` (zero smoothness/Lipschitz!) |
| 8 | `v6attack_disc_clear_all_capBOuterSlabs` | 49,138 | `UNCONDITIONAL SUBLEMMA` | Simultaneous all-`k` retraction via `cornerChart_lf` + `cornerChart_pw` (with `chain3` diameter bound) |
| 9 | `v6attack_disc_clear_all_slabs_bodyObs` | 49,849 | `UNCONDITIONAL SUBLEMMA` | Specialized to `Qv.Q.bodyObstacle_v4` (automatically preserves disjointness from all `swarmLiftParTorus`) |
| 10 | `v6attack_disc_clear_all_slabs_std` | 49,205 | `UNCONDITIONAL SUBLEMMA` | Specialized to `v6attack_stdStage3Obstacle Qv` (`bodyObstacle_v4 ∪ whitneyCores ∪ fullOuterCollars`) |
| 11 | `v6attack_disc_clear_all_neckAndSlabs` | 49,211 | `UNCONDITIONAL SUBLEMMA` | Clears full `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k` (1-line drop-in proof of `SwarmP1AF3R2Sub1_SlabRetraction`!) |

**Grand total**: `4` finalized modules (`2,476` lines), **`24 / 24` rooted `gate_file.sh` passes**, `0` warnings, `0` forbidden tokens, `git diff --name-only` empty.

---

## 6. Adversarial Seam Audit of New Stage-4 Skeletons (Advisory for `f3-extra` / `f3-s2` / `f3-r2` / `f3-close`)

1. **`SwarmP1AExtra_03_Stage4Reduction4D.lean` (L73–77, L262 — bare `P1AStage4Round1CleanInv`)**:
   - Bare `P1AStage4Round1CleanInv` only asserts `Disjoint (S2_r1.GA/GB l j).bodyCarrier (swarmRound2ModelExactNeckAndSlab Qv k)`. Universal quantification over arbitrary `S2_r1` satisfying only that invariant allows `(S2_r1.GA l j).bodyCarrier` to link `basisB k` (making `hS2Body_clear_exact` impossible for all `M_B k`). **Good news**: `03`'s parametric `swarmP1AExtra_torus_of_sub2_sub3` (`57,447`) and `04`'s `swarmP1AExtra_hP1A_v3_of_sub2_sub3_extraFull` already support strengthening `Inv2` (as `SwarmP1AF3_Close_01_Sub23Skeleton4D.lean` L116 does with `SwarmP1AF3CloseRound1Inv`!). Do **not** try to prove `Sub3` for bare `P1AStage4Round1CleanInv`.
2. **`SwarmP1AF3_S2_01_Skeleton4D.lean` (L270–279 — `F3S2OpenCapsClear.hOpen_other`)**:
   - Uses unpunctured `(sp.choiceA/B).coarseBodyEnv` instead of post-`y_min` punctured `branch.bodyEnv`, forbidding a top cap of branch 1 from intersecting the punctured-out center of branch 2's `baseCap`. Prefer `SwarmV5Close.swarmV5Close_branchResolution_of_pushed_branches` (`53,527`, as used in `SwarmP1AF3_Close_01_Sub23Skeleton4D.lean` L333–380).
3. **`SwarmP1AF3_R2_01_Skeleton4D.lean` (L296–308 — `SwarmP1AF3R2Sub4_TopCapCoreUpdate`)**:
   - Universally quantifies over `∀ M_B'` (requiring only `ValidCapB`, `S1`-clear, `S2Body`-clear, with no tie to `Inv2` or `Qv.capSmooth k B`), which lets an adversarial `M_B'` link a Stage-2 top-cap attaching circle `(S2_r1.GA l j).stage.basisA r` and obstruct `U.M_B = M_B'`. Use the witness-coupled canonical form (`M_B k := Qv.capSmooth k B`, matching `SwarmP1AF3CloseRound1Inv` / `SwarmP1AF3R2CanonicalExactInv`).
4. **Immediate drop-in closure**: `v6attack_disc_clear_all_neckAndSlabs` (`49,211`) in `V6Attack_02` directly discharges `SwarmP1AF3R2Sub1_SlabRetraction` (`R2_01` L183–207) and `f3-close` sublemma `2C` in one line.

