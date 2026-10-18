# DS-010 reviewer guide

Scope to review: `research/git_deepseek/DS-010-finite-point-cell/FinitePointCell.lean`
(source SHA256 `edabb137…`), receipt `coord/milestones/DS-010-FINAL/20261018T162921Z`, proof commits
`1605fe79` + `8acffa51`, handoff `b514c5ea`.

## What to check (decimal order)

1. **Statement fidelity**: the terminal theorem is the contract's permitted spelling:
   `∃ u : E4 → M, IsOpenEmbedding u ∧ (S ∪ {a}) ⊆ range u ∧ IsCompact (closure (range u))` with
   `[MetricSpace M] [ChartedSpace E4 M] [ContractibleSpace M]`, `a : M`, `S : Finset M`.  No
   supplied cell, engulfer, chart or connectivity premise (the only hypotheses are the instances).
2. **The 0-simplex**: `singleVertexPre` has faces `{{v}}`; `singleVertexComplex` is built with
   `ofAffineIndependent` (the domain is a subsingleton, so affine independence is trivial);
   `space = {v}`, `faces.Finite`, `card ≤ 2`.  These discharge DS-005's `hK`/`hdim`.
3. **`chartCellAt`**: `φ := chartAt E4 x`; `ε` with `ball (φ x) ε ⊆ φ.target`; `b z = φ x + (ε/2)•unitBall z`
   is an open embedding with range inside the target; `u = φ.symm ∘ b` is continuous (on-target
   `ContinuousOn`), injective (via `φ.right_inv`) and open
   (`OpenPartialHomeomorph.isOpen_image_of_subset_source`), hence an open embedding; `u 0 = x`.
4. **Induction**: `Finset.induction`; step uses DS-005 with `B = S ∪ {a}` fixed and
   `j = chartCellAtZero s`, `K = singleVertexComplex 0`, so `{s} = j '' K.space ⊆ H '' range u`;
   the new cell is `H ∘ u`; old points are fixed by `H`, the new point is the engulfed one.
   Check that the witnesses are `u`-preimages (`s` side uses `H z = s, z = u x`).
5. **Shrink**: `exists_ball_subset_of_finite` bounds the finite set in `ball 0 R`; `shrink_cell`
   uses `β z = R • unitBall z` with `range β = ball 0 R` and concludes
   `closure (range (u ∘ β)) ⊆ u '' closedBall 0 R` (compact) — check the `closure`/`image` step.
6. **Calibration**: `twoE0 = 2 • EuclideanSpace.single 0 1`, `twoE0_ne_zero` (coordinate 0 = 2),
   `calibration` for `M = E4, a = 0, S = {twoE0}` — a literal compiled instance, not a fixture.
7. **Hygiene**: no `sorry`/`admit`/`axiom`/`unsafe`/`partial`/`implemented_by`; all owned
   declarations depend only on `propext, Classical.choice, Quot.sound` (receipt `axioms.txt`).

## Known benign issue

One style warning at the `haveI : Subsingleton …` instance (`haveI` vs `have` suggestion); not an
error and not a mathematical issue.  The contract does not require zero warnings; the DS-009
receipt had a similar deprecated-name warning and this is recorded honestly.

## Boundaries

Only the finite-point precompact-cell producer: not compact engulfing, not bounded
finite-configuration movement (Codex), not center compression, not the global tube family, not the
Freedman theorem.
