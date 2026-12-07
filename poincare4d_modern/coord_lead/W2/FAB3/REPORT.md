STATUS: REDUCED (6 residuals: G1, G2, G3, G4, G5, G6)

# FAB3 — REPORT

Lane: FAB3 (worker, unsupervised). Authority: `coord_lead/W2/FAB3/GOALS.md` (2026-12-05T14:47Z).
Written: 2026-12-06T02:35Z (from `date -u`).

## Summary

The overall theorem (Freedman's 4D topological Poincaré) is **OPEN**. This lane has **not** closed
any goal. What it has done is compile **74 theorems** that discharge **39 of the ~60 clauses** of
`SmoothDoubleTubedCliffordNeckFamily` (`Outer/BKKPR20_Step3_SmoothDoubleTubeFamily5D.lean:27`) from
generic hypotheses, so that the remaining work for the family producer is the genuinely
geometric part.

**As of 2026-12-05T21:26Z the lane file #10 adds the reduction itself:** the G1 proposition
`Step3SmoothNeckFamilyProducer_FAB3` now *exists* as a `def` in the tree, and the frontier
residual 7 is **compiled-reduced** to it (together with A7's `Step3FingerMoveProducer_A7`):

* `step3_selectedA7RawNeckProducer_of_familyProducer_FAB3 : Step3FingerMoveProducer_A7 →
  Step3SmoothNeckFamilyProducer_FAB3 → Step3SelectedA7RawNeckProducerResidual5D`
* `step3_obligation_of_familyProducer_FAB3 : … → BKKPR20Step3Obligation5D_preparedSmoothNecks`
* `step3_neckData_of_tubeCharts_FAB3` — a `Step3SmoothNeckTubeCharts_FAB3` certificate (two tube
  charts + two blend data + the four endpoint agreements) produces the neck data `N` at **every**
  scale with the exact tube maps `N.ψ₁ = E₁ ∘ D₁.Φ_final δ`, `N.ψ₂ = E₂ ∘ D₂.Φ_final δ`.
* `step3_neckData_hNeckInj_FAB3` — the same certificate also produces the **guide-cylinder
  injectivity** `Set.InjOn N.ψᵢ (smoothNeckGuideCylinder N.εᵢ)`, the hypothesis that lane file #9
  needed and that **no lane in the tree had ever discharged**.  With it, the family's `hNeck₁_inj`
  and `hNeck₂_inj` clauses are discharged from the certificate too.

So the whole project now reduces, at this frontier, to **one** geometric construction: the tube
charts and the four endpoint agreements on one concrete prepared model.

All eleven lane files compile clean with `#print axioms` = exactly
`propext, Classical.choice, Quot.sound`. No `sorry`, `admit`, `axiom`, `unsafe`,
`implemented_by` or `native_decide` anywhere in the lane. No file outside the FAB3 lane was
edited.

**Correction issued 2026-12-05T19:26Z–19:41Z.** Lane file #7's hypothesis was **false** (it
demanded the neck core to miss the partner framing at the *same* index, but the neck's north cap
*is* the partner's positive push-off core). File #7's theorems are still true implications but
are geometrically vacuous; file #8 supplies the usable cross-index versions, compiles the
refutation of the false hypothesis, and identifies the neck core's three zones exactly.

## Compiled artefacts

| File | Theorems | Build result |
| :--- | :--- | :--- |
| `Outer/BKKPR20_Step3_FAB3_AlignedPartnerPushoff.lean` | 8 | OK, 3727 jobs |
| `Outer/BKKPR20_Step3_FAB3_LGCancelEmpty.lean` | 6 | OK, 3728 jobs |
| `Outer/BKKPR20_Step3_FAB3_EmptySumAlgebra.lean` | 3 | OK, 3730 jobs |
| `Outer/BKKPR20_Step3_FAB3_LGVacuousClauses.lean` | 6 | OK, 3731 jobs |
| `Outer/BKKPR20_Step3_FAB3_DiscVacuousClauses.lean` | 9 | OK, 3730 jobs |
| `Outer/BKKPR20_Step3_FAB3_SelfIntersectionClauses.lean` | 15 | OK, 3731 jobs |
| `Outer/BKKPR20_Step3_FAB3_DualVacuousClauses.lean` | 12 | OK, 3731 jobs |
| `Outer/BKKPR20_Step3_FAB3_DualCrossIndex.lean` | 15 | OK, 3738 jobs (2026-12-05T19:41Z) |
| `Outer/BKKPR20_Step3_FAB3_NeckInjectivity.lean` | 9 | OK, 3756 jobs (2026-12-05T19:52Z) |
| `Outer/BKKPR20_Step3_FAB3_FamilyProducer.lean` | 7 (+1 structure, +1 def) | OK, 3813 jobs (2026-12-05T21:43Z), 0 warnings |
| `Outer/BKKPR20_Step1_FAB3_LeveledTrade.lean` | 1 | OK, 3732 jobs (2026-12-05T23:19Z) |
| `Outer/BKKPR20_Step1_FAB3_LeveledTradeAssembly.lean` | 6 (+1 `def`) | OK, 3789 jobs (2026-12-06T02:23Z), 0 errors |

**Lane file #12 (2026-12-06T02:23Z) — G5 reduced to ONE hypothesis.**  The file compiles the
full assembly of the frontier residual 6 `W2PreparedLeveledTrade5D`:
`w2_leveledTrade_assembly_FAB3` proves *exactly* that residual's conclusion shape

```lean
∃ (T : BoundedSpreadMorseStructure5D hU D eU δ) (C' : BoundedSpreadBoundaryCollar5D T),
  T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ W2Pure23 T ∧ W2SameLevel T ∧ W2CollarVertical5D C'
```

from a wall-trapped source plus **one** hypothesis, the uniform local trade
`W2LocalTradeMove_FAB3 d`.  The route is **trade → re-level → verticalize**; verticalizing
last is essential (it preserves `F_self` and `critIdx` pointwise, so purity and same-level
carry over unchanged and no collar-agreement hypothesis is needed).  Also compiled:
`w2_leveledTrade_relevel_FAB3`, `w2_pure23_implies_no05_FAB3`,
`w2_leveledTrade_verticalCollar_FAB3`, `w2_leveledTrade_of_already_pure23_FAB3`,
`w2_leveledTrade_residual_alreadyPure_FAB3`.

**Two corrections to the earlier FAB3 analysis of G5.**  (i) The earlier plan
"trade → verticalize → re-level" is wrong.  (ii) The "GAP 2" objection (the iteration
engine's extra `W2LocalDistinctCriticalHeights5D` hypothesis) is **resolved**: G5's own
consumer `bkkpr20Step1BObligation5D_v2_of_leveledTrade`
(`Outer/BKKPR20_Step1_W2TradeLeveledStatement5D.lean:55`) obtains its source `S₂` from
`exists_w2_no05_capFree_wallTrapped_topShellPaths_5d`
(`Outer/BKKPR20_Step1_W2ZeroFiveClosure5D.lean:58`), whose conclusion at line 62 *does*
include `W2LocalDistinctCriticalHeights5D T`.  So the only remaining open ingredient of G5
is the local trade itself (the belt-crossing geometry **and** the index-4 → index-2
direction, for which no compiled local move exists anywhere in the tree).

Exact command (one build at a time, after `ps -axo comm | grep -c -E '/lean$'` ≤ 10):

```
PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" \
  lake build Poincare4DModern.Outer.BKKPR20_Step3_FAB3_FamilyProducer
```

## What is proved

1. **The `L`-vs-partner intersection sets are EMPTY** for the aligned partner `G` of S3's compiled
   `exists_step3_alignedPartnerDuals` ⇒ the exact `L_g_cancel` clause is `= 0`, and the six `L_g*`
   zone / finiteness / transversality clauses are vacuous.
2. **The partner avoids every inner Whitney boundary** ⇒ the family's `G_disj_bdy` clause.
3. **The paired push-off family is locally finite.**
4. **The seven DISC-vs-partner clauses** hold whenever the disc core range is disjoint from the
   partner framing range — true on A6's concrete model, **not** proved for the general partner.
5. **The ten self-intersection clauses** hold whenever the partner's framing is **injective** and
   the two normal offsets are **separated** (`r₀ + r₀ < ‖v₁ - v₂‖`). `step3_hsum_G_of_injective_FAB3`
   is the exact `hsum_G` clause.
6. **The six `dual_g*` clauses + `dual_g_cancel`** hold whenever the neck core range is disjoint
   from the partner framing range **at a different index** — the version the family states
   (every `dual_g*` clause carries `k₁ ≠ k₂`). `step3_dual_g_cancel_cross_FAB3` is the exact
   `dual_g_cancel` clause.
7. **The neck core is exactly** partner push-off caps ∪ `L` belt ∪ the two neck bands:
   `step3_neckCore_eq_gPos_core_FAB3`, `step3_neckCore_eq_L_core_FAB3`,
   `step3_neckCore_eq_gNeg_core_FAB3`.
8. **A compiled refutation** of the same-index disjointness:
   `step3_neckCore_notDisj_partner_FAB3` and
   `step3_dual_gPos_sameIndex_nonempty_FAB3`.
9. **The exact reduction** of the cross-index condition to four conditions
   (`step3_dual_crossIndex_of_parts_FAB3`), via
   `SmoothDoubleTubeNeckData.disjoint_core_of_parts`.
10. **The five `hNeck*` clauses** of the family, conditionally: `step3_hNeck1_inj_FAB3`,
    `step3_hNeck2_inj_FAB3` (from the guide-cylinder injectivity that
    `exists_smoothNeckData_from_guides` supplies, plus `N.εᵢ ≤ 1/16`),
    `step3_hNeck1_avoid_rest_FAB3`, `step3_hNeck2_avoid_rest_FAB3` (from the three zone
    disjointness conditions) and `step3_hNecks_disj_FAB3` (from the disjointness of the two
    band images).
11. **The reduction of frontier residual 7** to the single open geometric statement
    `Step3SmoothNeckFamilyProducer_FAB3` (plus A7's finger-move producer), and the compiled
    bridge from a tube-chart certificate to the neck data at every scale.
12. **The guide-cylinder injectivity**, i.e. the last hypothesis of lane file #9 that no lane had
    discharged: `step3_guideCylinder_subset_B_cyl_FAB3`, `step3_guideCylinderInj1_FAB3`,
    `step3_guideCylinderInj2_FAB3`, `step3_neckData_hNeckInj_FAB3`.  With these, the five
    `hNeck*` clauses of the family are discharged from the certificate.
13. **The strengthened trade forward projection** (lane file #11, G5): the hit-domain equality,
    the global monotonicity of `F` along the flow, and the global radial displacement `≤ 4`
    are now exported — `w2_exists_trade_forward_projection_strong_FAB3`.

## What is NOT proved (honest list)

* **G1** — the family producer itself. No `SmoothDoubleTubedCliffordNeckFamily` exists anywhere in
  the tree. The proposition `Step3SmoothNeckFamilyProducer_FAB3` now exists as a `def` (file #10)
  and file #10 compiles the certificate→neck-data bridge, but the **certificate itself** (the two
  tube charts `E₁ E₂`, the two blend data `D₁ D₂`, and the four endpoint agreements
  `hF₁₀ hF₁₁ hF₂₀ hF₂₁`) is not supplied for any model. Still open inside the producer:
  `G_bij` (for the general partner), `D_small`, `lf_family` for the disc ∪ neck family, the
  `gPos/gNeg_retained_disj_KW` clauses (for the general partner), the four `neck*_disj_KW` /
  `neck*_disj_bdy` clauses, `disc_avoid_neck*`, `L_avoid_neck*`, the *establishment* of the
  `hNeck*` clauses' hypotheses, and `disc_g_cancel` in general
  (the disc core lies in the collar's inner HOLE, so the partner genuinely meets it:
  `disc_g_cancel` is a genuine signed cancellation, NOT an empty sum). The hypotheses of files
  #5–#8 (partner injectivity, offset separation, the three disjointness conditions) are **not**
  established for the general prepared input.
* **G2** — `Step3SelectedA7RawNeckProducerResidual5D`. **Reduced (compiled)** to
  `Step3SmoothNeckFamilyProducer_FAB3` + A7's `Step3FingerMoveProducer_A7` by
  `step3_selectedA7RawNeckProducer_of_familyProducer_FAB3`; still OPEN as a theorem.
* **G3** — `step3PreparedSmoothNeckWitness_nonvacuous`. Not started.
* **G4** — **PREMISE REVISED**: A7's `Outer/BKKPR20_Step3_A7_CollarSystem5D.lean` **does compile**
  (verified 2026-12-05; `Build completed successfully (3747 jobs)`, standard axioms only), so
  GOALS.md's statement that it is uncompiled is outdated. A7's real open residual is
  `Step3FingerMoveProducer_A7` (`Outer/BKKPR20_Step3_A7_Interface5D.lean:59`); `Accept/A7.lean`
  does not exist. Nothing re-proved in a `_FAB3_` file yet.
* **G5** — `W2PreparedLeveledTrade5D`. **Work started 2026-12-05T21:46Z; first compiled step
  2026-12-05T23:19Z.** It is the deepest residual that **no other lane claims** and it is
  independent of the Step 3 geometry, so FAB3 works it. The *predecessor*
  `W2WallTrappedOneFourTrade5D` is refuted (S1B's compiled Euclidean counterexample,
  fixed-wall chamber obstruction); the *repaired* leveled statement has its already-pure branch
  compiled (`w2_leveledTrade_of_already_pure23`) and its remaining belt-crossing geometry open,
  so a refutation of the repaired statement is not expected.
  **What is now compiled** (lane file #11, `Outer/BKKPR20_Step1_FAB3_LeveledTrade.lean`):
  `w2_exists_trade_forward_projection_strong_FAB3` — S1B's own step-2 strengthening of
  `w2_exists_trade_forward_projection_5d`, exporting the hit-domain equality
  `G = {x | ∃t, F (Φ t x) = b ∧ 0 < Y.lieDeriv F (Φ t x)}`, the global monotonicity of `F`
  along `Φ`, and the global radial displacement `|r (Φ t x) - r x| ≤ 4`. The proof re-runs the
  compiled proof from the same flow source, so the compiled theorem's conclusions are literally
  recoverable from this file's.
  **What is NOT proved:** the smooth embedded belt-crossing circle in the regular 4D level
  (S1B's step 6, which S1B explicitly states is not yet proved), and — the only other open
  ingredient — the **index-4 → index-2** direction of the local trade (no compiled local
  move exists for it anywhere in the tree).  The *assembly* into a
  `BoundedSpreadMorseStructure5D` with `W2Pure23 ∧ W2SameLevel ∧ W2CollarVertical5D` is
  **now compiled** (lane file #12, see above); it is discharged by
  `w2_leveledTrade_assembly_FAB3` from the single hypothesis `W2LocalTradeMove_FAB3 d`.
  The `WallTrappedSelfIndexedStructure → BoundedSpreadMorseStructure5D` conversion is
  no longer an obstacle: the engine's output already *is* a
  `WallTrappedSelfIndexedStructure` and `toBoundedSpread` is used inside the compiled
  assembly.
* **G6** — `Accept/FAB3.lean` not created; blocked on G2 by GOALS.md rule.

## Exact next step

1. **G1: build the `Step3SmoothNeckTubeCharts_FAB3` certificate on A6's concrete model.**
   A6's `mkPreparedInput_A6` (compiled,
   `Outer/BKKPR20_Step3_A6_PreparedInputNonVacuity5D.lean:1783`) gives a prepared input on
   S²×S²; `G_of_delta_A6`, `gPos_A6`/`gNeg_A6` and `exists_euclidean_neck_exactBlend_interior_A6`
   supply most ingredients. A6 stopped before the assembly (no
   `Outer/BKKPR20_Step3_A6_SmoothNeckNonVacuity5D.lean`, no `Accept/A6b.lean`), so that piece is
   unclaimed. **On A6's model `χ` is a singleton, so every `k₁ ≠ k₂` clause (including all six
   `dual_g*` clauses and `dual_g_cancel`) is vacuous** — file #8's work is exactly what makes the
   assembly tractable.
   **CORRECTION of the earlier plan (2026-12-05T21:26Z):** A6's `chart1_A6` / `chart2_A6` chart
   the **attaching** sphere `att_A6` (proved by `chart1_A6_eq_att`), *not* a tube, so they cannot
   serve as the certificate's `E₁ E₂`; and A6's blueprint endpoint maps `HG_A6` / `HL_A6` were
   never written to disk.  The route is to write those endpoint maps (closed formulas) in a
   `_FAB3_` file and discharge the four `hF` agreements against `G_of_delta_A6` and `L_base_A6`.
2. **G5** (active goal since 21:46Z): `W2PreparedLeveledTrade5D` — compiled proof, or compiled
   refutation plus a repaired statement.  Lane file #11 (23:19Z) already compiles S1B's
   step-2 strengthening.  Next: S1B's **step 6**, the smooth embedded belt-crossing circle in
   the regular 4D level, then the assembly into a `BoundedSpreadMorseStructure5D` with
   `W2Pure23 ∧ W2SameLevel ∧ W2CollarVertical5D`.  It is unclaimed by any other lane.
3. Then G1's family instance, then G2; then G3 (now reachable independently, since the singleton
   `χ` needs only one family instance); then G4; G6 last.

## Trail

`coord_lead/W2/FAB3/HANDOVER.md` current as of 02:35Z; `PROGRESS.md` appended 02:23Z;
`coord_lead/W2/INTERFACE_NOTES.md` appended 02:29Z (RESULT for lane file #12).
