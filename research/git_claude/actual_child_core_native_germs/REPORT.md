# CL-ACTUAL-CHILD-CORE-NATIVE-GERMS: report

## Header

- Contract: integration `f2711516f`. ACK `b8cb67cde`. Freeze `4e8debe71`.
- Owner: Claude-Q alone; no new models and no overlapping worker.
- Source: Freedman 1982, printed pp. 385 and 388: C3 consists of the original child cores and their mapping cylinders, and Lemma 4.2 needs an immersed surface.

## Result

`Poincare4D.ActualChildCoreNativeGerms.childCoreNativeGermTarget_holds : childCoreNativeGermTarget` is PROVED. The raw consumer gives `childCoreNativeGerm_exact`.

For EVERY `T`, `hT`, `w` and EVERY original interior point `x` of the child core disk (`‖x‖ < outerRadius m`), in the SAME native manifold `ieSet T v` with the `ieFamily` instances (`v = (T.children 1 w).1`), there is a total `g : ℂ → ieSet T v` that:
- is `ContMDiffAt IPlane JFour ∞` at `x`;
- has injective `mfderiv` at `x`;
- agrees on an actual neighbourhood of `x` with the LITERAL `truncC3Map T w (Sum.inl y)`.

There is no smoothness, chart, germ or rank premise and no replacement disk.

## Proof

**Block level** (`ChildCoreBlock.lean`, for every finite signed kink count). Every ORIGINAL CP3 block chart `blockMap sign i` reads the ORIGINAL `coreDisk sign` as the affine plane `y ↦ (y, 0)` on its whole source (`core_blockChart`).
- **Outside chart** (`freeBase`). Both sides are `outsideInclusion (y, 0)`, via `core_on_outerPiece`.
- **Port disk chart `a`** (`dist (y, center a) < 1/2`):
  - *Collar* `portRadius ≤ dist`, including the PORT TRANSITION CIRCLE. The chart is the `outsideInclusion` branch and the core is on the outer piece.
  - *Hole* `dist < portRadius`, including the KINK DOUBLE POINT `center a`. The core is `localInclusion (localAxis …)`. Its realization is `portMap (z, 0)` on both a left and a right port (`homeo_localAxis`, from the literal `closedRealization_left/right`, by rfl; the right port carries the `signedSwap`). `portMap` is an involution, so `diskPoint = (y, 0)` and `diskChart_diskPoint` applies.
- **Cover.** Every interior point lies in a port chart (`dist < 1/2`) or in the outside chart (`dist ≥ 1/2 > portRadius` for all ports) (`exists_blockSrc`). Chart sources lie in the open disk (`norm_lt_of_blockSrc`).
- **Both branches at a double point.** The two source points `center (k, false)` and `center (k, true)` of each kink get their own port charts. Each branch is read as the plane `(y, 0)`, with the signed swap on the other branch. Nothing is excluded.

**Native level** (`ChildCoreGerm.lean`).
- **Chart.** The child block chart `i` of `w` is the member `childChartIndex T w i = Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl ⟨⟨w, rfl⟩, i⟩))))` of the parent's `ieFamily`, and its value is literally `blockIn T 2 w (blockMap …)` (`childChart_val`). `φ = lChartDiffeo (ieFamily T v) …` is a genuine `PartialDiffeomorph`, with source `blockSrc i`.
- **Representative.** `g = φ ∘ (y ↦ (y, 0))`.
  - Smoothness: `φ` is smooth on its open source.
  - Rank: `mfderiv_comp`, with root's `chart_derivative_injective` for `φ` and `(id, 0)` for the inclusion.
  - Germ equality: on the open preimage of the chart source, `childChart_val` + `core_blockChart` + `truncC3Map_inl`.

## Receipts

All receipts: Lean 4.35, environment `9d383455cf77…`, zero warnings, watchdog clear.

| receipt | exit | source | olean | peak RSS |
|---|---|---|---|---|
| ChildCoreGermTarget-001 (frozen) | 0 | f902eb4138eb | b65fba6a18ab | 4.03 GB |
| ChildCoreBlock-001 | 0 | 4ec48c163667 | 372eb74701fe | 4.07 GB |
| ChildCoreGerm-001 | 0 | 590491716ffd | f8ecf7727180 | 4.07 GB |
| AuditChildCoreGerm-001 | 0 | 87ef7ffa3a5f | 102593de12d3 | 4.79 GB |

- **Gate.** ALL20 (5 + 9 + 5 + 1, 6 of them generated); std3; owned and transitive safety; closure 83220. The target is SUPPLIED twice with the exact frozen type.
- **USES (16 direct suppliers).**
  - Native manifold: `ieFamily`, `lChartDiffeo`, `lChartDiffeo_source`, `lChartDiffeo_apply`.
  - Block charts: `blockMap`, `diskChart_diskPoint`, `portMap_portMap`, `outside_mem`, `diskSource_norm_lt`, `freeBase_subset`.
  - Core: `coreDisk`, `core_on_outerPiece`, `core_on_holePiece`.
  - Rank and map: `chart_derivative_injective`, `truncC3Map`, `truncC3Map_inl`.
- **Pins.**
  - Scope-built suppliers (IncomingAtlas, LocalAtlas, BlockAtlas, KinkCharts, SmoothAtlasTarget, ThirdCoreNativeTransverse, TruncatedC3Incidence) equal their committed receipts.
  - The Poincaré4D base-library modules (FiniteKinkCore, FiniteKinkOutsideAtlas, FiniteNormalCharts, KinkyPlumbing, GlobalPlumbingCore) resolve to the shared `stable435` lake build, first on root's committed LEAN_PATH. They have no per-scope receipt; their olean hashes are recorded in `SUPPLIER_PINS.json`.
  - There was no full build and no census.

## Frozen-statement adjustments (notation only, logged in FREEZE.md)

1. `Metric.mem_closedBall_zero_iff` does not exist in this Mathlib; it was replaced by the root-level `mem_closedBall_zero_iff`. This is a proof term inside the statement, and `FiniteKinkCore` uses the same name.
2. The unused binder `hT` was renamed `_hT`; the type is alpha-equivalent. `hT` is genuinely unnecessary here, because the child CP3 charts need no marked chart.

There is no substantive specification defect.

## Scope and limitations (OPEN)

- The germs are pointwise and local: one chart per interior source point. They are not a single global immersion. Each double point has two branches, so the core is immersed, not embedded.
- The boundary circle `‖x‖ = outerRadius` and the seam to the track are NOT covered; boundary-seam and cylinder regularity are separate.
- The disk + cylinder source quotient and the same-map descent are root's (`6f7be4356`) and are not duplicated.
- Not claimed: transversality of the child core against other pieces, genericity, framing, Whitney disks, DET.
- The original theorem remains OPEN.
