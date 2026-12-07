# FAB3 — HANDOVER (current)

Last rewritten: 2026-12-06T02:35Z (from `date -u`).
Lane: FAB3 (worker, unsupervised). Authority: `coord_lead/W2/FAB3/GOALS.md` (2026-12-05T14:47Z).
Standing rules 1–7 of GOALS.md are in force (truth first, FAB3-only writes, one build at a
time, current HANDOVER, no invented times).

## Goal status

| Goal | Statement | Status |
| -: | :--- | :--- |
| G1 | `Step3SmoothNeckFamilyProducer_FAB3` — the smooth double-tube neck family on a prepared input, at every DET scale | **PARTIAL** — the proposition EXISTS in the tree as a `def` (file #10, `Outer/BKKPR20_Step3_FAB3_FamilyProducer.lean`), and file #10 compiles the bridge `step3_neckData_of_tubeCharts_FAB3`: a `Step3SmoothNeckTubeCharts_FAB3` certificate (two tube charts + two blend data + the four endpoint agreements) yields the neck data `N` at EVERY scale with the exact tube maps **and** the guide-cylinder injectivity (`step3_neckData_hNeckInj_FAB3`). **74 compiled theorems** cover the disjointness / emptiness / self-intersection / neck-injectivity clauses of `SmoothDoubleTubedCliffordNeckFamily` (files #1–#9 plus Section 2b of #10). Still **not** proved: the certificate itself — the two tube charts and the four `hF` endpoint agreements on a concrete model — and hence the family producer |
| G2 | `Poincare4DModern.Outer.Step3SelectedA7RawNeckProducerResidual5D` (`Outer/BKKPR20_Step3_SelectedA7RawNecks5D.lean:14`) | **OPEN, but REDUCED (compiled)** — file #10 proves `step3_selectedA7RawNeckProducer_of_familyProducer_FAB3`: the residual follows from G1's producer **plus** A7's `Step3FingerMoveProducer_A7`, using only compiled lane pieces (S3's collar producer, A7's `toLocallyFiniteGeometry`, `step3_fixedRawGeometry`, `exists_step3_fixedRawPreparedInput`) |
| G3 | `step3PreparedSmoothNeckWitness_nonvacuous` (brief `coord_lead/W2/A6/CONTINUE1.md`) | **OPEN** — not started. On A6's model `χ` is a singleton, so only one family instance is needed; this makes G3 reachable *independently* of the general producer once the certificate exists |
| G4 | Re-prove in `_FAB3_` files the theorems of A7's `Outer/BKKPR20_Step3_A7_CollarSystem5D.lean` that G2 needs | **OPEN — PREMISE REVISED**: that file **does compile** (verified 2026-12-05: `lake build Poincare4DModern.Outer.BKKPR20_Step3_A7_CollarSystem5D` → `Build completed successfully (3747 jobs)`; `exists_dual_collar_system_A7` and `exists_dual_spheres_from_clean_whitney_discs_A7` print axioms exactly `[propext, Classical.choice, Quot.sound]`). GOALS.md's "uncompiled" premise is **outdated**. A7's actual open residual is `Step3FingerMoveProducer_A7` (`Outer/BKKPR20_Step3_A7_Interface5D.lean:59`); `Accept/A7.lean` does not exist. Nothing re-proved in a `_FAB3_` file yet |
| G5 | `Poincare4DModern.Outer.W2PreparedLeveledTrade5D` (`Outer/BKKPR20_Step1_W2TradeLeveledStatement5D.lean:20`) | **PARTIAL — the ASSEMBLY is now compiled** (file #12): `w2_leveledTrade_assembly_FAB3` proves *exactly* G5's conclusion shape from a wall-trapped source plus **one** hypothesis, the uniform local trade `W2LocalTradeMove_FAB3 d`. A refutation is **not** expected: G5 has no `T.slabCut = S.slabCut` clause and its output type has no wall fields, so A1's fixed-wall obstruction does not apply. **The only remaining open ingredient is the local trade itself**: (a) the belt-crossing geometry (S1B's step 6) and (b) the **index-4 → index-2** direction, which has no compiled local move anywhere in the tree |
| G6 | `theorem fab3_closed : BKKPR20Step3Obligation5D_preparedSmoothNecks` in `Accept/FAB3.lean` via `Poincare4DModern.Accept.step3_closed` | **OPEN** — blocked on G2 by GOALS.md rule |

**The overall theorem (Freedman's 4D topological Poincaré) is OPEN.** Nothing in this lane is
CLOSED.

## Files in the FAB3 lane

| File | Compile status | Notes |
| :--- | :--- | :--- |
| `Poincare4DModern/Outer/BKKPR20_Step3_FAB3_AlignedPartnerPushoff.lean` | **OK** — `Build completed successfully (3727 jobs)` (2026-12-05T14:54Z) | Lane file #1. 8 printed theorems, axioms exactly `[propext, Classical.choice, Quot.sound]` |
| `Poincare4DModern/Outer/BKKPR20_Step3_FAB3_LGCancelEmpty.lean` | **OK** — 3728 jobs (15:33Z) | Lane file #2, imports #1. 6 printed theorems |
| `Poincare4DModern/Outer/BKKPR20_Step3_FAB3_EmptySumAlgebra.lean` | **OK** — 3730 jobs (16:12Z) | Lane file #3, imports #2. 3 printed theorems |
| `Poincare4DModern/Outer/BKKPR20_Step3_FAB3_LGVacuousClauses.lean` | **OK** — 3731 jobs (16:18Z) | Lane file #4, imports #3. 6 printed theorems |
| `Poincare4DModern/Outer/BKKPR20_Step3_FAB3_DiscVacuousClauses.lean` | **OK** — 3730 jobs (16:39Z) | Lane file #5, imports #3. 9 printed theorems |
| `Poincare4DModern/Outer/BKKPR20_Step3_FAB3_SelfIntersectionClauses.lean` | **OK** — 3731 jobs (17:21Z) | Lane file #6, imports #3. **15 printed theorems** |
| `Poincare4DModern/Outer/BKKPR20_Step3_FAB3_DualVacuousClauses.lean` | **OK** — 3731 jobs (17:49Z) | Lane file #7, imports #3. 12 printed theorems. **Its hypothesis is FALSE at the same index — use file #8's `_cross_` versions instead** (see "CORRECTION" below) |
| `Poincare4DModern/Outer/BKKPR20_Step3_FAB3_DualCrossIndex.lean` | **OK** — 3738 jobs (19:41Z) | Lane file #8, imports #7 and `…_DoubleTubeCrossTransport5D`. **15 printed theorems**: the three-zone identification of the neck core, the compiled REFUTATION of file #7's same-index hypothesis, the cross-index `dual_g*` clauses, the four-part reduction |
| `Poincare4DModern/Outer/BKKPR20_Step3_FAB3_NeckInjectivity.lean` | **OK** — 3756 jobs (19:52Z) | Lane file #9, imports #8 and `…_SmoothNeckExtendedBand5D`. **9 printed theorems**: the five `hNeck*` clauses of the family |
| `Poincare4DModern/Outer/BKKPR20_Step3_FAB3_FamilyProducer.lean` | **OK** — 3813 jobs (21:43Z), **0 errors, 0 warnings** | Lane file #10, imports `…_SelectedA7RawNecks5D`, `…_SmoothNeckDataFromGuides5D` and #9. **7 printed theorems** + 1 structure + 1 `def`, zero `sorry` |
| `Poincare4DModern/Outer/BKKPR20_Step1_FAB3_LeveledTrade.lean` | **OK** — 3722→3732 jobs (23:19Z), 0 errors | Lane file #11 (G5). **1 printed theorem** `w2_exists_trade_forward_projection_strong_FAB3` |
| `Poincare4DModern/Outer/BKKPR20_Step1_FAB3_LeveledTradeAssembly.lean` | **OK** — **3789 jobs (2026-12-06T02:23Z)**, 0 errors | Lane file #12 (G5). **6 printed theorems** + 1 `def`: `w2_leveledTrade_relevel_FAB3`, `w2_pure23_implies_no05_FAB3`, `w2_leveledTrade_verticalCollar_FAB3`, `w2_leveledTrade_of_already_pure23_FAB3`, `w2_leveledTrade_residual_alreadyPure_FAB3`, `w2_leveledTrade_assembly_FAB3`; plus `def W2LocalTradeMove_FAB3 (d : ℝ) : Prop`. Axioms exactly `[propext, Classical.choice, Quot.sound]`, 0 `sorry` |
| `Poincare4DModern/Accept/FAB3.lean` | NOT CREATED | Only for G6, after G2 |
| `coord_lead/W2/FAB3/HANDOVER.md` | this file | rewritten 2026-12-06T02:35Z |
| `coord_lead/W2/FAB3/PROGRESS.md` | appended 2026-12-06T02:23Z | one line per milestone |
| `coord_lead/W2/FAB3/REPORT.md` | rewritten 2026-12-06T02:35Z | first line `STATUS: REDUCED (6 residuals: G1, G2, G3, G4, G5, G6)`; lists lane file #12 |
| `coord_lead/W2/INTERFACE_NOTES.md` | append-only; last FAB3 entry 02:29Z | RESULT for lane file #12 filed |

## Exact build command and last result

```
cd /Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern
ps -axo comm | grep -c -E '/lean$'      # must be ≤ 10
PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" \
  lake build Poincare4DModern.Outer.BKKPR20_Step1_FAB3_LeveledTradeAssembly
```

Last result (2026-12-06T02:23Z): **OK**, `Build completed successfully (3789 jobs)`, 0 errors.
`#print axioms` on the six exported theorems: exactly
`propext, Classical.choice, Quot.sound`. `grep -c sorry` on the file: **0**.

## CORRECTION (2026-12-05T19:26Z–19:41Z) — lane file #7's hypothesis is false

Lane file #7 discharges the six `dual_g*` clauses and `dual_g_cancel` from a
same-index disjointness hypothesis that is **false**; file #8 supplies the usable
cross-index versions, compiles the refutation of the false hypothesis, and identifies the
neck core's three zones exactly. File #7's theorems remain true implications but are
geometrically vacuous.

## G5 analysis (active goal since 2026-12-05T21:46Z) — UPDATED 2026-12-06T02:35Z

### The statement

`W2PreparedLeveledTrade5D` (`Outer/BKKPR20_Step1_W2TradeLeveledStatement5D.lean:20`):

```
input : S : WallTrappedSelfIndexedStructure, C : CappedBoundaryCollarData5D S
hyp   : (∀ t : HalfLine, δ t ≤ 1/8) → W2No05 S.toBoundedSpread → W2CapFreeSlabs5D S →
         HasControlledEndPaths5D S.toBoundedSpread 1 → W2SameLevel S.toBoundedSpread →
concl : ∃ (T : BoundedSpreadMorseStructure5D) (C : BoundedSpreadBoundaryCollar5D T),
         T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ W2Pure23 T ∧ W2SameLevel T ∧ W2CollarVertical5D C
```

### Fact (a) — a refutation is NOT expected

G5 has **no** `T.slabCut = S.slabCut` clause, and its output type
`BoundedSpreadMorseStructure5D` (`Outer/BKKPR20_Step1_OneFourTradingAndSameLevel5D.lean:183`)
has **no wall fields at all**. A1's obstruction
`w2_no_pure23_same_walls_of_merging_bottom_colors`
(`Outer/BKKPR20_Step1_W2TradeWallObstruction5D.lean:104`) concludes
`¬ ∃ T, T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧ W2Pure23 T` — it needs the *cut* equality,
which G5 does not require. So A1's compiled refutation of the predecessor
`W2WallTrappedOneFourTrade5D` does **not** transfer to G5.

### Fact (b) — a DEFECT-style weakness in G5

The conclusion constrains neither `T.F_self` nor `T.critIdx` relative to `S`. The consumer
`bkkpr20Step1BObligation5D_v2_of_leveledTrade` (same file, `:55`) uses only `hW` and
`hVert` from the trade output, so the weak statement may well suffice. Recorded as an
observation only — not a licence to weaken anything.

### The assembly route — ALL COMPILED in lane file #12

1. **Local trade** — `w2_trade_wallTrapped_from_local_moves`
   (`Outer/BKKPR20_Step1_W2TradeIteration5D.lean:40`) turns a *uniform* local-move rule into
   a wall-trapped structure whose critical points are all of index 2 or 3 (`W2Pure23`),
   preserving `Wctrl`, `r_sm`, `slabCut` and `δ_wall`.
2. **Re-levelling** — `w2_sameLevel_of_wallTrapped_A5`
   (`Outer/BKKPR20_Step1_A5_SameLevelClosure5D.lean:341`) moves every critical point to its
   exact index height, preserving `Wctrl`, `r_sm`, `slabCut`, `δ_wall`, `critIdx` and the
   exact critical set. Since it preserves `critIdx` and the critical set, **purity
   survives**; and it produces `W2SameLevel`.  Re-proved in the lane as
   `w2_leveledTrade_relevel_FAB3`.
3. **Verticalization** — `exists_w2_verticalized_boundedSpread_5d`
   (`Outer/BKKPR20_Step1_W2Verticalize5D.lean:328`) produces the unit-vertical collar
   `W2CollarVertical5D` while preserving `Wctrl`, `r_sm`, `F_self` and `critIdx`.

**The order is trade → re-level → verticalize.**  Verticalizing *last* is essential: the
verticalization replaces the vector field on the collar, so if it were run before the
re-levelling the re-levelling's compactly supported moves would have to be shown to miss
the collar.  Running it last, the verticalization preserves `F_self` and `critIdx`
pointwise, so **both** `W2Pure23` and `W2SameLevel` are carried over unchanged, and no
agreement hypothesis is needed at all.

The composed statement is `w2_leveledTrade_assembly_FAB3`, whose conclusion is *exactly*
G5's conclusion shape.

### The two structural gaps — GAP 2 RESOLVED, GAP 1 still open

* **GAP 2 — RESOLVED.**  The iteration engine requires `W2LocalDistinctCriticalHeights5D`
  (`Outer/BKKPR20_Step1_W2CriticalReordering5D.lean:32`), which G5's own hypotheses do not
  supply.  But G5's consumer `bkkpr20Step1BObligation5D_v2_of_leveledTrade` obtains its
  source `S₂` from `exists_w2_no05_capFree_wallTrapped_topShellPaths_5d`
  (`Outer/BKKPR20_Step1_W2ZeroFiveClosure5D.lean:58`), whose conclusion at **line 62 DOES
  include `W2LocalDistinctCriticalHeights5D T`**; and the A5 re-levelling does not need it
  either.  So the hypothesis is available at the point of use.
* **GAP 1 — STILL OPEN.**  The engine's `Bad` predicate
  (`Outer/BKKPR20_Step1_W2TradeIteration5D.lean:39`) admits index-1 **or** index-4.  But the
  only compiled local trades are `w2_finish_raw_one_to_three_trade_5d`
  (`Outer/BKKPR20_Step1_W2TradeBirthAssembly5D.lean:84`, wall-trapped) and
  `w2_finish_raw_bounded_one_to_three_trade_5d`
  (`Outer/BKKPR20_Step1_W2TradeBirthBoundedAssembly5D.lean:76`, bounded), and **both** carry
  `hip : S.critIdx p = 1` — the index-1 → index-3 direction only.  A tree-wide
  `grep -rn "critIdx p = 4"` finds **nothing**.  The index-4 → index-2 trade is entirely
  unbuilt.

### The geometry that is still open

The local move's geometric content — the connecting orbit and the **smooth embedded
belt-crossing circle** in the regular 4D level (S1B's step 6) — is not proved.  See
`coord_lead/W2/S1B/TRADE_DISC_HANDOVER.md` and lane file #11
(`Outer/BKKPR20_Step1_FAB3_LeveledTrade.lean`, which compiles S1B's step-2 strengthening).
The project-local route is `contDiffAt_comp_chart_symm` / `contDiffOn_comp_chart_symm` plus
`mfderiv`; Mathlib's IFT (`ContDiffAt.implicitFunction`) needs the nonzero-derivative
condition that file #11's `0 < Y.lieDeriv F (Φ (τ x) x)` supplies.

## G1 analysis (primary goal) — findings as of 2026-12-06T02:35Z

The concrete blocker is the certificate `Step3SmoothNeckTubeCharts_FAB3`
(`Outer/BKKPR20_Step3_FAB3_FamilyProducer.lean:91`), i.e. the two tube charts `E₁ E₂` and
the four endpoint agreements

```
hF₁₀ : ∀ z ∈ Metric.ball 0 D₁.r_H, E₁ (D₁.H₀ z) = step3CapFrameMap G neckSouthStereoInv v₁ (refl ℝ (Euc 2)) z
hF₁₁ : ∀ z ∈ Metric.ball 0 D₁.r_H, E₁ (D₁.H₁ z) = step3CapFrameMap L (neckGnomonicInv 1) 0 reflectV1Euc2CLE z
hF₂₀ : ∀ z ∈ Metric.ball 0 D₂.r_H, E₂ (D₂.H₀ z) = step3CapFrameMap L (neckGnomonicInv (-1)) 0 (refl ℝ (Euc 2)) z
hF₂₁ : ∀ z ∈ Metric.ball 0 D₂.r_H, E₂ (D₂.H₁ z) = step3CapFrameMap G neckSouthStereoInv v₂ (reflectV1Euc2CLE.trans reflectV0Euc2CLE) z
```

on A6's concrete model `M = SphereS2 × SphereS2`.

Key facts established:

* A6's `chart1_A6` / `chart2_A6` chart the **attaching** sphere (proved by
  `chart1_A6_eq_att`), so they **cannot** serve as `E₁ E₂`.
* A6's partner is `G_of_delta_A6 hδ = G0_A6.reparamS2 (mobiusBoostZDiffeo_A6 hδ)` with
  `v1_A6 = !₂[-1/2, 0]`, `v2_A6 = !₂[1/2, 0]`; A6's Clifford sphere is
  `L_of_params_A6 hδ hrL hrL_le = (L_base_A6.reparamS2 (latStretchDiffeo_A6 hδ)).shiftFrame 0 r_L …`.
* The four S3 cap-match theorems (`Outer/BKKPR20_Step3_SmoothNeckCapFrameMatches5D.lean`)
  identify the *target* side of each agreement with the **shifted / reparametrized**
  spheres: `step3_capFrame_match_Gpos` (:17), `_Lnorth` (:38), `_Lsouth` (:58), `_Gneg`
  (:74); `_Gneg` additionally uses `.reverseOrientZ4D`.
* A6's REPORT contains a complete blueprint for the missing Module 3b, with closed-form
  endpoint maps `HG_A6` / `HL_A6` and the plan to invoke
  `exists_euclidean_neck_exactBlend_interior_A6` twice (neck 1: `H₀ = HG_A6 (-1)`,
  `H₁ = HL_A6 1`, `lam₀ = 0`, `lam₁ = 1`; neck 2: `H₀ = HL_A6 (-1)`, `H₁ = HG_A6 1`,
  `lam₀ = 1`, `lam₁ = 0`).  **These maps were never written to disk.**
* On A6's model `χ` is a **singleton**, so every `k₁ ≠ k₂` clause (all six `dual_g*`
  clauses and `dual_g_cancel`) is vacuous — file #8's work is what makes the assembly
  tractable.

## Exact next step

1. **G1 (primary).** Write the endpoint maps as closed formulas in a new lane file
   `Poincare4DModern/Outer/BKKPR20_Step3_FAB3_NeckEndpointMaps.lean`:

   ```lean
   def HG_A6 (t₀ : ℝ) (z : Euc4) : Euc4 :=
     let A := rc_A6 - sG_A6 * z 2; let B := z 3
     WithLp.toLp 2 ![z 0, z 1, rc_A6 - Real.sqrt (A ^ 2 + B ^ 2),
       t₀ + (4 / Real.pi) * Real.arctan (B / A)]

   def HL_A6 (σ : ℝ) (z : Euc4) : Euc4 :=
     let pL := L_base_euc_A6 (WithLp.toLp 2 ![z 0, z 1, σ], WithLp.toLp 2 ![z 2, -σ * z 3])
     let X₀ := -pL 3
     let X₁ := 2 * (pL 1 + 2 * pL 0 ^ 2 - 2)
     let y := (pL 0 + X₁) / 2 - 7 / 2
     let A := yG_A6 - y
     let B := σ * R_L_A6 - pL 2
     WithLp.toLp 2 ![X₀, X₁, rc_A6 - Real.sqrt (A ^ 2 + B ^ 2),
       σ + (4 / Real.pi) * Real.arctan (B / A)]
   ```

   and discharge, in that file, their `ContDiff` on `Metric.ball 0 r_H_A6`, their derivative
   data at `0` (the `hJ₀`/`hJ₁` clause of `NeckBlendData_A6`), and the four chart
   agreements against `G_of_delta_A6` / `L_of_params_A6` via the compiled lemmas
   `mobiusTo4_A6_of_neckSouthStereo`, `L_base_euc_A6_polar_formula`,
   `neckSouthStereo_scaled_smoothSouthCapDisk`, `neckPolarGnomonic_scaled_smoothNorthCapDiskL`,
   `att_A6_extMap_of_y_ge`, `att_A6_extMap_near_arch`.  Then build the certificate
   structure and feed it to `step3_neckData_hNeckInj_FAB3`.
2. **G5 (secondary).** The only remaining input is the local trade — the belt-crossing
   geometry plus the **index-4 → index-2 local move**, which must be built from scratch.
   The statement to prove is `W2LocalTradeMove_FAB3 d` (file #12's `def`), for the
   index-4 direction, matching the shape of the compiled
   `w2_finish_raw_bounded_one_to_three_trade_5d`.
3. Then G2; then G3 (reachable independently once the certificate exists, since the
   singleton `χ` needs only one family instance); then G4; G6 last.

## Trail

* `coord_lead/W2/FAB3/HANDOVER.md` — this file, rewritten 2026-12-06T02:35Z.
* `coord_lead/W2/FAB3/PROGRESS.md` — appended 2026-12-06T02:23Z (file #12 rebuild).
* `coord_lead/W2/FAB3/REPORT.md` — `STATUS: REDUCED (6 residuals: G1, G2, G3, G4, G5, G6)`;
  rewritten 2026-12-06T02:35Z to list lane file #12.
* `coord_lead/W2/INTERFACE_NOTES.md` — FAB3 RESULT of 2026-12-06T02:29Z for lane file #12.
