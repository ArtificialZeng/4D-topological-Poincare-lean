# CL-RESUME-JUNCTION-OUTSIDE-COVER: report

## Header

- Contract: integration `005961bda`. ACK `1ca0630a0`. Freeze `850f7ccf9`.
- Author identity on all commits: `Claude proof engineer <claude@local.invalid>` (per-command `-c`).
- Owner: Claude-Q, same session and model. No new model, no other scope, no push.
- Not duplicated:
  - Codex-2's LOCAL half-neighbourhood IFT and endpoint theorem. Its scope is uncommitted apart from its target freeze, so only the COMMITTED atlas lemmas underneath were used.
  - Root's negative-corner blow-up, Codex-4's negative local arc, and Codex-3's positive-time whole cylinder.

## Result

`Poincare4D.ActualJunctionOutsideCover.junctionOutsideCoverTarget_holds : junctionOutsideCoverTarget` is PROVED. The literal raw consumer gives `junctionOutsideCover_exact`.

**Global clauses.**
- `junctionQ t τ = (τ - I t/8, 0)` (`junctionQ_eq`).
- The LEFT junction's actual circle equality `((τ + 1 : ℝ) : loopCircle) = (τ : loopCircle)` (`loop_left`, by `AddCircle.coe_add_period`).

**Per junction.** For every original `T`, `hT`, `w` and junction `j` (both plumbing signs, through the parent sign), under the native `lChartedSpace (ieFamily T (parent w))`, take `δ = jEta T w j / 2`. Then `0 < δ`, `δ < t₁` and `δ < 1/8` (since `jEta ≤ 1/32`). Write "the OUTSIDE half" for `t ≤ δ`, `|τ - jTau j| ≤ δ` and `jSide j (τ - jTau j) ≤ 0`; `t = 0` and the endpoint `τ = jTau j` are INCLUDED. On it:
1. **Lift.** `outsideLift j τ ∈ [1/2, 1]` (`lift_mem`): `τ + 1` at the left (`τ ≤ 0`, NOT assumed `≥ 0`) and `τ` at the right (`τ ≥ 1/2`).
2. **Physical exactness (`physical`).** `fVal (truncC3Map (Sum.inr ⟨(t, circleCoordinate.symm τ), ht⟩)) = blockIn T 1 v (outsideInclusion o)` with `(o.1, o.2) = ((parentCoord (lift, 0)).1, (1 - t) • (parentCoord (lift, 0)).2)`.
   - This uses `outsideArcFormula_holds` on the CLOSED arc at the lift, transported back by the circle equality.
   - Then `thirdCoreTrack` unfolded and `homotopyFun_outside`/`outsideHomotopy`. The normal radius is REDUCED to `(1 - t)·normalRadius`.
3. **Junction chart readout (`chart_readout`).** `junctionQ t τ ∈ fSrc … (junctionIndex T w j)`, and `fMap … ⟨junctionQ t τ, _⟩` IS that literal value.
   - `jWC_out` gives weight `1`, with equality included, so the polar point is the outside collar `jOut`.
   - `jChart_parent` holds for `Im ≤ 0`, i.e. also at `t = 0` through the seam agreement.
   - `cdisk_out` applies by `outside_radius`. Strictly inside the arc this is `parent_base_free`. At the endpoint it is `jz_slice_norm`: the outside radius depends only on `Re`, so the slice value `portRadius` also holds for `Im = -t/8 ≠ 0`, which extends `eam_jPoint`'s seam-only argument.
   - `jDisk_jOut` and `parent_lift` identify the coordinates with 2.
4. **Cover.** There are `n`, global `ContMDiff IPlane JFour ∞` maps `e i : ℂ → ieSet` and compact `K i`, with every literal value on the outside half in `⋃ i, e i '' K i`.
   - `K` is the compact outside half-rectangle `outsideRect j δ`: `Re ∈ [-δ, 0]` or `[1/2, 1/2 + δ]`, `Im ∈ [-δ/8, 0]`. On it `g z = (z, 0)` lands in the junction `fSrc = jSW`.
   - My `ieChartCompactPieceCoverTarget_holds` (`235b98763`) gives the pieces, equal to `fMap` there, hence to the literal value by 3.

## Receipts

All receipts: Lean 4.35, environment `af227191415e…`, zero warnings, watchdog clear. Each olean hash equals the committed `objects/`.

| receipt | exit | source | olean | peak |
|---|---|---|---|---|
| JunctionOutsideTarget-001 (frozen) | 0 | 237adba4eb2c | e9ad5883b568 | 4.02 GB |
| JunctionOutside-001 | 0 | fabf3a2fdd55 | 51015f75dea3 | 4.08 GB |
| AuditJunctionOutside-001 | 0 | 814709372c5a | 9e25ab439c32 | 4.78 GB |

- **Gate.**
  - ALL28 (10 + 17 + 1; 9 of them generated, 0 private), std3, owned and transitive safety, closure 85894.
  - SUPPLIED ×2 with the exact frozen type (producer and exact consumer).
  - CONSUMES edges, each on the consumer's own closure: target → `chart_readout`, `chart_readout` → `physical`, target → `ieChartCompactPieceCoverTarget_holds`.
  - NOT-USED: Codex-2's `endpoint_readout` and `junctionTrackPieceCoverTarget` (not even in the environment).
- **USES (15 direct suppliers, all in the producer closure).**
  - Originals: `outsideArcFormula_holds`, `homotopyFun_outside`, `outsideHomotopy`, `thirdCoreTrack`, `truncC3Map_inr`.
  - Junction chart: `jChart_parent`, `jWC_out`, `jDisk_jOut`, `cdisk_out`, `jDist_PP`, `jEta_pos`, `parent_base_free`, `jz_slice_norm`.
  - Circle: `AddCircle.coe_add_period`.
  - Mine: `ieChartCompactPieceCoverTarget_holds`.
- **Environment.**
  - My objects directory, then my committed `actual_compact_chart_piece_cover` LEAN_PATH verbatim (1109 entries). That path is my compact-chart objects followed by root's COMMITTED `actual_local_track_branch_readout` path.
  - The atlas objects are the committed `claude/…/actual_three_stage_smooth_atlas`, with no changes in `git status`.
  - **Object/import location.** Prepend `research/git_claude/actual_junction_outside_cover/objects`, then `import JunctionOutside`, namespace `Poincare4D.ActualJunctionOutsideCover`.
- **Probes.** See `PROBE_PROVENANCE.md`: 6 runs, one failed (an unreduced projection).

## Remaining scope (NOT claimed)

- Only the OUTSIDE half-neighbourhood of each junction is covered. The LOCAL half (`jSide j (τ - jTau j) > 0`) is Codex-2's parameter-IFT scope, and the full junction neighbourhood is their combination.
- No missing supplier was found; every needed atlas lemma was already committed.
- Not claimed: a full C3 cover, Whitney/DET, the original theorem. The original theorem remains OPEN.
