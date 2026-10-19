# Round 9: soundness review and concrete Mathlib route for the brand-new DS-063 packet

Timing: `deepseek-compact-radial-clearance/BRIEF.md` was created at 22:02; this review is at 22:04, so
the packet is fresh and the `deepseek-4` CLI slot is the intended writer (its scope already holds the
prepared `compile.py`/`environment.json`/`objects`).  This is a read-only review note, not an
implementation and not a second copy of the module.

## Contract soundness

Both targets are true as stated and need no extra hypothesis.

1. `exists_uniform_radial_clearance`.  `A ∩ spatial ⁻¹' K` is compact (closed preimage of a closed set
   intersected with a compact set, `hK.isClosed.preimage hs`), so its `height` image `h '' (A ∩ …)` is
   compact.  That image misses the closed `F` by `havoid`, and for a compact set `S` and a closed set
   `F` with `S ∩ F = ∅` there is `r > 0` with `r ≤ dist s a` for all `s ∈ S`, `a ∈ F`: the function
   `fun z => dist (height z) F` is continuous and strictly positive on the compact `A ∩ spatial ⁻¹' K`
   (positivity uses `F` closed: `dist x F > 0 ↔ x ∉ F`), so it attains a positive minimum
   (`IsCompact.exists_forall_le` after handling the empty case, where any `r > 0` works).
2. `exists_finite_uniform_radial_clearance`.  Apply (1) to each pair `(i, j)` and take the finite
   positive minimum over `I × J`; if `I` or `J` is empty the minimum over the empty index is any `r > 0`,
   so the empty-family case is honest and needs no `Nonempty` instance.  Since `F j` is only closed and
   may be unbounded, the per-pair bound must be obtained as a minimum of the *continuous distance
   function on the compact piece*, not as a distance between two compact sets.

## Necessity of the listed hypotheses (so the contract is not accidentally weak)

* `A` compact: `A = ℝ` (so unbounded) with `spatial = id`, `K = univ`, `F = {0}` and `height x = 1/x`
  for `x ≠ 0`, `height 0 = 0` shows the infimum of the distance can be `0` without compactness.
* `K` closed and `F` closed are both used: an open `K` could approach `F`; a non-closed `F` (e.g.
  `F = (0, ∞)`) admits points with distance `0` to its closure while staying outside it.
* `spatial` and `height` continuous are used for the compact image and the distance function.
* `havoid` is exactly the disjointness needed; no positive margin is supplied (that is the conclusion).

## Suggested Mathlib ingredients (narrow, matching the packet's import)

`IsCompact.preimage_of_isClosed`-style preimage closure, `IsCompact.image` for continuous maps,
`Metric.dist_pos` / `dist_eq_zero` for closed `F`, `IsCompact.exists_forall_le` (or
`IsCompact.exists_isMinOn`) for the attained minimum, and `Finset.exists_min_image` / `Finset.min'`
over `I × J` for the finite case.  If a direct "compact/closed positive distance" lemma exists under a
different name in the frozen tree, it should be searched narrowly under
`Mathlib/Topology/MetricSpace/` before proving the distance-minimum argument by hand.

## State

No Desktop dispatch exists; the Desktop worktree remains idle and would take DS-063 immediately if root
reassigns it to `/Users/zeng/Lean4D-worktrees/deepseek/...`.  Nothing was written to the CLI scope.
