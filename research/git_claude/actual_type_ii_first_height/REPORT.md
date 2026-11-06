# CL-ACTUAL-TYPE-II-FIRST-HEIGHT: author report

Claude proof engineer (LEAD-011), branch `agent/claude`, exclusive scope
`research/git_claude/actual_type_ii_first_height/`.
- Exact raw from Codex root's spec `CX-TYPE-II-NEXT-ORIGINAL-CONSUMER-SPEC-20261107`
  (`codex-desk/.../actual_type_ii_next_original_consumer_spec/REPORT.md`): S10 item 4, its first step.
- Freeze commit `74c2cf50b`.

## Result

The frozen `firstHeightRefinementTarget` (`TypeIIFirstHeightTarget.lean`, sha256 `6b7c6832…`) is proved as
`firstHeightRefinement_holds`, with official Lean 4.35. The axioms are only `propext`, `Classical.choice` and
`Quot.sound`.

**Setting.** For the original `T`, `D`, `w : Vertex T (D + 1)`, a literal middle-third word `e` and any `ε > 0`, put
`L = gapCentre e`, `w₀ = gapHalfWidth e` and `P = stagePlacement T D w`.

1. **The exact finite trace of every immediate successor of `w`.**
   - The source pieces `K (h, v) = hatch h ∩ sourceRead⁻¹ (tubeOf T (D + 2) v)` in the two ORIGINAL hatches are
     compact.
   - They lie strictly inside the open hatches.
   - They are pairwise disjoint.
   - Exhaustive: on `truncDisk 2`, a source point is read into a successor tube iff it lies in one of its pieces.
     No nonemptiness is assumed.
2. **The produced first height.**
   - Cantor exits `L ∓ W` with `w₀ < W < w₀ + ε`, and a margin `0 < κ < W - w₀`.
   - A continuous `θ₁`.
   - Injective Cantor-exit values `a (h, v)`, each within `κ` of `L ± W`, with `θ₁ = a (h, v)` on `K (h, v)`.
   - `|θ₁ - (L + boxHeight W)| ≤ κ` everywhere, with equality outside both hatch interiors.
   - The clasp separation.
3. **Boundary, gap and the original stage objects.**
   - `θ₁ = L` on the edge, and the closed-gap biconditional holds on `truncDisk 2`.
   - The ORIGINAL box `= {xy ∈ tubeOf (D + 1) w ∧ height ∈ closedGap e} = P '' spanBox 2 L w₀`.
   - The same-child `J`, `Fdisk`, with every old mark recovered.
   - The complete open room `E`, which also contains `heightLift θ₁ '' spanDomain`.
   - The pointwise marked boundary `P (heightLift θ₁ (innerCircleMap 2 u)) = (Fdisk (u, 2), L)`.
   - `d₁ = P '' (heightLift θ₁ '' truncDisk 2)` is a flat 2-cell, and `d₁ ∩ B` is exactly the marked circle.

## Proof

1. **Source read** (`sourceRead_tube`). If `spanMap p = tubeChart (u, ζ)` with `‖ζ‖ ≤ 2`, the point is
   `diskFramedBox L 1 (u, conj (collarNormal u) · ζ, 0)`. So the SAME placement reads
   `toPair (stdPath T (D + 1) w c)` with `c = G (diskTwist _)` and `‖c.2‖ = ‖ζ‖`. This uses
   `stagePlacement_diskFramedBox` and `norm_gauge_diskTwist`.
2. **Successors are strictly inside** (`succ_strict`, `succ_read_strict`). By `stdPath_succ`, `stdPattern_eq_chart`
   and `childChart_interior`, a successor point is `stdPath T (D + 1) w c` with `‖c.2‖ < 2`. Then `injective_stdPath`
   and the injectivity of `toPair` apply.
3. **The trace.**
   - A truncated-disk point read into a successor tube lies over the ORIGINAL tube: its lift at height `L` lands in
     the stage box, then `stagePlacement_holds` gives the box image and region injectivity.
   - So it lies on the edge or a hatch (`truncDisk_inter_preimage`).
   - The edge reads normal norm exactly `2` (`spanMap_innerCircleMap`), which is excluded.
   - On a hatch, `spanMap_hatchLow_apply` / `spanMap_hatchHigh_apply` read `tubeChart (cA/cB, z)`, so `‖z‖ < 2`. The
     affine hatch maps are homeomorphisms (`affHomeo`), so the point is interior.
4. **Compactness and disjointness.**
   - The source read is continuous on `spanDomain` through the open room `E`.
   - Tubes are closed, by compact `Parameters`.
   - Successor tubes are disjoint (`disjoint_stdPath`), and so are the hatches (`disjoint_spanHatchLow_spanHatchHigh`).
5. **The height.**
   - `exists_symmetric_cantor_exits` gives `η` and `W = w₀ + η`; then `κ = η/2`.
   - `exists_exitLevels_near` gives injective exit values near `L ∓ W`. Composed with the injective code
     `v ↦ (v : ℕ)`, they define `a`.
   - Distinct hatch tags are separated because the two `κ`-windows are disjoint (`κ < W`).
   - `exists_relevel_finset` produces `θ₁` on the nonempty pieces inside the open hatches. There the base
     `L + boxHeight W` is constant `L ∓ W` (`boxHeight_of_hatchLow/High`).
6. **Clasp separation.** This is a direct case split.
   - On the lower hatch, `θ₁ ≤ L − W + κ < L`; on the upper hatch, `θ₁ ≥ L + W − κ > L`.
   - `(r, 0)` never meets the upper hatch, and `(r + 2π, 0)` never meets the lower one (coordinate bounds).
   - Off the hatches, `θ₁` is the base, which separates by `boxHeight_clasp_lt` and the clasp sign lemmas.
   - Deviation from the spec's sketch: the spec argued via "clasp in the collar, hatches disjoint from the collar".
     The ORIGINAL hatches are centred at the clasp ends `(1/8, 0)`, `(2π − 1/8, 0)`, so they do meet the clasp arc,
     and that sketch does not apply. The statement is unchanged.
7. **Closed gap.** On a hatch, `θ₁` stays strictly outside `closedGap e = [L − w₀, L + w₀]`, since `κ < W − w₀`. On
   the edge, `θ₁ = L`.
8. **Flatness.** `isFlatTwoCell_heightLift_truncDisk` gives a flat prototype disk, transported by the genuine
   `WhiteheadPlacedFlat.IsFlatTwoCell.image_of_openOn` under the same `E`.
9. **Intersection.** It follows from the closed-gap biconditional, injectivity on the region, and the box image.

## Receipts

All receipts come from official `environment/build.py`, with exit 0 on the first attempt. Every log is empty or
contains only gate and `#print axioms` output (zero warnings). All three use environment sha256 `f081047b…`, which
includes this scope's Mathlib union overlay (certificate `1a17cfdf…`, regenerated by
`environment/make_mathlib_overlay.py`).

| module | receipt | peak RSS | time |
|---|---|---|---|
| TypeIIFirstHeightTarget (frozen, rechecked OK) | `-001` | 3.61 GB | 17 s |
| TypeIIFirstHeight | `-001` | 3.72 GB | 10 s |
| AuditTypeIIFirstHeight | `-001` | 4.38 GB | 144 s |

**Development probe.** All 12 probe runs are archived with source and log in `dev/probe-runs/`, together with the
runner. They are not evidence. The failures were:
- 002–003: the `congrArg` unification pitfall in `toPair_injective`;
- 005–006: `affHomeo` inverse algebra, a nonexistent simp lemma, and a rewrite needing `lowMap` unfolded;
- 008: `Real.pi_gt_three` missing (now `pi_gt'`), and no `Fintype (Succ …)` instance;
- 010–011: the raw consumer. The gate caught a `sorryAx` from an unfilled `γ`, then a `tubeOf` / literal-set rewrite
  failed.

## Audit (`AuditTypeIIFirstHeight-001`)

- **Origin of names.** The frozen target and 31 consumed original declarations come from their original modules.
  These include `stdPath_succ`, `disjoint_stdPath`, `stdPattern_eq_chart`, `childChart_interior`,
  `cantorExitLevels`, `exists_symmetric_cantor_exits`, `exists_exitLevels_near`, `gapCentre_mem_closedGap`,
  `closedGap`, `exists_relevel_finset`, the hatch definitions and apply lemmas, `truncDisk_inter_preimage`,
  `spanMap_innerCircleMap`, `heightLift`, `boxHeight`, `boxHeight_clasp_lt`, `isFlatTwoCell_heightLift_truncDisk`,
  the genuine `IsFlatTwoCell.image_of_openOn`, and the proved stage placement / open room / same-child lemmas.
- **std3 and safety.** All 63 owned declarations pass std3 with no unsafe/partial/implementedBy: 8 in the target
  module and 55 in the proof module.
- **Exact type.** The proof has exactly the frozen target type.
- **Direct consumption.** 27 pairs are checked, following generated auxiliary proofs.
- **Owned supplier frontier.** 32 modules, listed in the log. None is a shrinking, reembedding, nullity or
  standardness module.
- **Full transitive closure.** It has 87790 names and 1010 project modules. Three supplier-internal "Shrink" modules
  are reached only through the original design, and they are reported.
- **Raw consumer.** `exact_raw_first_height` is written with the literal ORIGINAL hatches, literal successor tubes
  `toPair '' range (stdPath T (D + 2) v)` and the literal stage box. It states:
  - every successor trace on the truncated disk lies in a hatch;
  - a continuous `θ₁` with injective Cantor-exit values, constant on each actual successor trace;
  - the flat placed disk;
  - its exact intersection with the stage box, a circle at the gap centre.

## Same-packet completion: the common finite-gap margin (root `3464b8a9c`)

Root's acceptance requires a common positive finite-gap margin for the SAME `a`. It is supplied as the frozen
expanded literal `firstHeightMarginTarget`. That target is `firstHeightRefinementTarget` with exactly one inserted
clause after the exit-value clauses of the same `a`. A diff shows only two added lines, and the raw bytes are
unchanged. The clause is
`∃ δ > 0, ∀ i y, |y − a i| < δ → ∀ v : List Bool, v.length < e.length + 3 → y ∉ closedGap v`.

**Proof.** `firstHeightMargin_holds` destructures the SAME tuple of `firstHeightRefinement_holds`, so no new `a` is
chosen. It inserts `common_margin`: for each index, `CantorExit.exists_ball_avoiding_gaps (ha i) (e.length + 3)`,
then the finite minimum (`Finset.min'`), or `δ = 1` for an empty index.

| module | receipt | peak RSS | time |
|---|---|---|---|
| TypeIIFirstHeightMarginTarget (frozen, second line of `TARGET_FREEZE.sha256`) | `-001` | 3.61 GB | 4 s |
| TypeIIFirstHeightMargin | `-001` | 3.62 GB | 10 s |
| AuditTypeIIFirstHeightMargin | `-001` | 4.38 GB | 133 s |

All are exit 0 on the first attempt with zero warnings. Probe runs 013–015 are archived, and none failed.

**Audit.** 5 owned declarations pass std3, and the proof has exactly the frozen type. The pairs `common_margin` →
`exists_ball_avoiding_gaps` and `firstHeightMargin_holds` → `firstHeightRefinement_holds` / `common_margin` are
consumed. The closure has 87804 names and 1012 project modules.

The raw consumer is `exact_raw_first_height_margin`. It states, for the SAME tuple, with literal hatches, tubes and
`closedGap`:
- a continuous `θ₁`, and injective exit values constant on the actual successor traces;
- ONE margin `δ > 0` that avoids every literal gap of word length `< e.length + 3`;
- a flat placed disk.

## Commits

| commit | content |
|---|---|
| `74c2cf50b` | ACK of the Codex spec, environment, frozen target with receipt `-001` |
| `f7728702e` | Proof, audit, their `-001` receipts, REPORT, MANIFEST and the probe archive |
| `aa23241f7` | ACK of root `3464b8a9c`; frozen margin target with receipt `-001` |
| (this commit) | Margin proof, margin audit, their receipts, REPORT/MANIFEST update |

## Not claimed; next

Not claimed:
- later refinements, nesting and limit traces, and the all-depth radial avoidance that supplies Freedman §6 (1)–(4);
- the hairs and their one-disk incidence;
- the shared-prefix identification of the paper's diagonal index (§5, pp. 398–402);
- relative Lemma 8.1, and Step 3 / `hstar₃`;
- Casson standardness, DET or Poincaré.

No desired `θ`, disjoint disk family, shrinking or quotient flatness is an input. The original 4D topological Poincaré
theorem remains INCOMPLETE.
