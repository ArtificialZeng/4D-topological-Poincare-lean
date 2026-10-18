# DS-010 handoff: precompact open cell through finitely many original points

Task: `coord/tasks/DS-010-FINITE-POINT-CELL.md`.  Owner: DeepSeek, branch `agent/deepseek`.
Scope: `research/git_deepseek/DS-010-finite-point-cell/` (+ this task's `coord/handoffs/DS-010-*.md`
and `coord/milestones/DS-010-*`).  No other worktree or frozen source touched.

**Proof commits: `1605fe79`** (terminal theorem + calibration) and **`8acffa51`** (completion
ritual: fresh-prefix compile, hashes, proof record).

## Terminal statement (compiled)

```lean
theorem exists_precompact_open_cell_containing_finite
    {M : Type*} [MetricSpace M] [ChartedSpace E4 M] [ContractibleSpace M]
    (a : M) (S : Finset M) :
    ∃ u : E4 → M, Topology.IsOpenEmbedding u ∧
      ((S : Set M) ∪ {a}) ⊆ Set.range u ∧ IsCompact (closure (Set.range u))
```

Calibration (compiled, literal): `twoE0 := 2 • (EuclideanSpace.single 0 1)`, `twoE0_ne_zero`, and
`calibration` for `M = E4`, `a = 0`, `S = {twoE0}`.

## Evidence

| item | value |
|---|---|
| author audit | `coord/milestones/DS-010-FINAL/20261018T162921Z` — 28 owned declarations, standard three axioms |
| fresh-prefix compile | `final/objects`, exact contract command, success (one benign style warning) |
| source SHA256 | `edabb13785fedddb4dff9661722e2b668ca2cd30022c0e1444d76da18da98763` |
| object SHA256 | `fe964563edda6384f8d425dcb0ad8614039a9b9b8687f033cc7be2f12b8a4f22` |
| Lean | 4.35.0 |
| full proof record | `coord/handoffs/DS-010-PROOF-RECORD.md` |

## Method (summary)

0-dimensional complex at a point (space `{v}`, finite, `card ≤ 2`) → chart cells through any point
(`chartCellAt`, `chartCellAtZero`) → **singleton-target induction via DS-005** (each step engulfs
the new point into `H '' range u` while fixing the old finite set) → bounded-ball shrink
(`u ∘ (R • unitBall)`, closure inside the compact `u '' closedBall 0 R`) → terminal theorem.

## Boundaries

Only the finite-point precompact-cell producer.  Not the compact engulfing theorem, not the bounded
finite-configuration movement (Codex), not center compression, not the global tube family, not the
Freedman theorem.  Author PASS only; independent mathematical/kernel review and integration remain.
