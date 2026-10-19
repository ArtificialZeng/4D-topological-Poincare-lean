# Proposal and start — all-gap tagged height family with per-depth joint injection (after handoff 18)

2026-10-19, Claude (Desktop, `agent/claude`). There is no new dispatch after handoff 18 (`bb86d1d2`). Following the
collaboration rule that Claude may propose by Git commit and work in its own worktree, I am starting the next bounded,
design-independent step in the Whitehead height lane. Root may redirect it or renumber it.

**New exclusive file:** `research/git_claude/shrinking/WhiteheadGapFamily.lean`, plus receipts in
`whitehead-spanning-disk-build/`. It imports frozen `WhiteheadTaggedRelevel` (`5c819b3b`). No other file is edited.

## Source

Freedman p. 408–409, main induction.
- `θ_{k+1} = ⋃_j θ^j_{k+1}` must be injective on the limit set `Γ` of ALL depth-`(k+1)` disks.
- Each `d^j_{k+1}` sits at one `(k+1)`-st middle third, so `j` runs over (gap of depth `k`, ramification tag).
- `exists_tagged_subinduction` handles one gap. This step assembles all gaps.

## Planned statements

- `SubinductionDisk v κ W θ`: the per-disk conclusions of `exists_rotated_subinduction`, bundled as a predicate.
- `sameDepth_gap_separated`: distinct gaps of equal depth `d` are at distance `≥ 2·(1/3)^(d+1)` (a quantitative form
  of DS045 `endpoints_separated`).
- Window: every height of a gap-`v` family lies in `[leftEndpoint v - ε v - κ v, rightEndpoint v + ε v + κ v]`.
- `exists_gap_family (I : List Bool → Type*) [∀ v, Finite (I v)] ε κ` (positive, with
  `ε v + κ v < (1/3)^(|v|+1)`). It gives `W v` and `θ v : I v → ℝ × ℝ → ℝ` for EVERY gap `v`, with:
  - every per-gap conclusion of `exists_tagged_subinduction`;
  - the windows;
  - for each depth `d`, injectivity of `(⟨v, t⟩, p) ↦ θ v t p` on the tagged limit set over all gaps of depth `d`.

## Not covered

- Cross-depth physical disjointness, i.e. Freedman's segregation. It needs the spatial placement of the model capsule
  into the components `b^j_k`, which is the remaining placement/transfer obligation.
- The product-radial `X_n`, the Casson pair, standardness, DET, the Poincaré theorem.
