# DS-010 progress: claim + first compiled core (single-vertex complex)

**Claimed scope**: `research/git_deepseek/DS-010-finite-point-cell/` only (contract
`coord/tasks/DS-010-FINITE-POINT-CELL.md`, integration `f7ae0ee9`/`DS-010-FINITE-POINT-CELL.md`;
readiness handoff `DS-010-ready-for-desktop.md`).  Source preserved; DS-009 untouched.

## Compiled (official Lean 4.35, contract bank `fresh_gate_02/objects`)

`FinitePointCell.lean`, receipt `coord/milestones/DS-010-CORE/20261018T162024Z/`
(`AUTHOR_KERNEL_PASS_PENDING_PEER`, **9 owned declarations**, standard three axioms):

| declaration | content |
|---|---|
| `stdVertex` | the abstract 1-point complex on `Fin 1` (nonempty subsets) |
| `vertexMap` | its image at a single vertex `v : E4` |
| `vertexMap_union` | `⋃ s ∈ (vertexMap v).faces, ↑s = {v}` |
| `singleVertexComplex` | the **0-dimensional simplicial complex at `v`** via `ofAffineIndependent` |

This was the first blocking obligation: DS-005 needs a finite complex whose image contains the
new point; the 0-simplex at the point is exactly it.  The `space` lemma
(`(singleVertexComplex v).space = {v}`) is the immediate next step (the face `{v}` has convex hull
`{v}`); it is deliberately **not** stated in this commit so the source stays strictly compiled.

## Round 7 update: `space` lemma compiled

`singleVertexComplex_space` is proved and compiled (the direct `singleVertexPre` route: faces
`{{v}}`, the subsingleton union, the face membership and `convexHull {v} = {v}`), receipt
`coord/milestones/DS-010-CORE2/20261018T162247Z`, **10 owned declarations**, standard three axioms.
The earlier `map`-based draft was replaced; the `stdVertex`/`vertexMap` definitions are kept only if
they remain useful (they are not needed by the current proof).

## Plan (from the contract and the consumer review)

1. ~~`singleVertexComplex_space`~~ done; ~~`faces_finite`~~ done; ~~`card ≤ 2`~~ done (receipt
   `DS-010-CORE3`).
2. `chartCellAt (x : M)`: an open embedding `E4 → M` through `x` (the chart at `x` composed with a
   small ball parametrisation; this is the base cell of the induction).
3. **Singleton-target induction via DS-005**: for `S : Finset M`, repeatedly add one point `s`:
   apply `exists_contractible_cell_engulfing_retaining_compact` with the current cell `u`, the
   current finite set as `B` (compact, fixed), `j` = the chart at `s`, and `K` = the 0-simplex at
   `j⁻¹ s`; the conclusion `{s} ⊆ H '' range u` gives the new cell `H ∘ u`, retaining the old
   points.
4. **Bounded coordinate-ball shrink**: from the final cell `u` and finite `A ⊆ range u`, take
   `R > ‖u⁻¹ x‖` for all `x ∈ A`, and use `u ∘ (ball parametrisation)`; its closure is inside the
   compact `u '' closedBall 0 R`.
5. Terminal theorem `exists_precompact_open_cell_containing_finite` + the calibration
   (`M = E4`, `a = 0`, `S = {2e₀}`, `2e₀ ≠ 0`).

No acceptance claim; the terminal theorem is not yet proved.  Next commits continue the plan in
order.

## Round 8 update: finiteness and dimension of the 0-simplex

`singleVertexPre_faces` (faces = `{{v}}`), `singleVertexComplex_faces_finite` and
`singleVertexComplex_dim` (`card ≤ 2`) compiled; receipt
`coord/milestones/DS-010-CORE3/20261018T162347Z`, **13 owned declarations**, standard three axioms.
The DS-005 induction hypothesis `hK : K.faces.Finite` and `hdim` are thus discharged for the
single-vertex complex.  Next: `chartCellAt` (base cell through an arbitrary point) and the
singleton-target induction.

## Round 9 update: chartCellAt compiled

`chartCellAt (x : M) : ∃ u : E4 → M, IsOpenEmbedding u ∧ x ∈ range u` is proved (official compile,
author audit **14 owned declarations**, standard three axioms, receipt
`coord/milestones/DS-010-CELL/20261018T162603Z`):

* `φ := chartAt E4 x`, `ε > 0` with `ball (φ x) ε ⊆ φ.target`;
* `b z := φ x + (ε/2) • unitBall z` is an open embedding (unit-ball open embedding composed with
  the affine homeomorphism `smul`/`addLeft`), with `range b ⊆ φ.target`;
* `u := φ.symm ∘ b`: continuous (`ContinuousOn.comp_continuous`), injective (via `φ.right_inv`),
  open (`OpenPartialHomeomorph.isOpen_image_of_subset_source`), hence an open embedding;
* `u 0 = φ.symm (φ x) = x`, so the point is in the range.

Next: the singleton-target induction over `Finset` using DS-005, then the bounded-ball shrink and
the terminal theorem with the calibration.

## Round 10 update: singleton-target induction compiled

`chartCellAtZero` (cell with `u 0 = x`, via translation) and
`exists_cell_containing_finset` (the **Finset induction**) are proved: official compile, author
audit **18 owned declarations**, standard three axioms, receipt
`coord/milestones/DS-010-INDUCTION/20261018T162659Z`.

Step (insert `s` into `S`): with the inductive cell `u` containing `S ∪ {a}`, apply DS-005 with
`B := S ∪ {a}` (compact, fixed), `j := chartCellAtZero s` and `K := singleVertexComplex 0`; the
engulfing gives `{s} ⊆ H '' range u`, and `H ∘ u` is the new cell (old points fixed by `H`, the new
point supplied by the engulfing).  The witness construction uses `u`-preimages of the engulfed
points, with `H` fixing the old ones.

Remaining: the bounded-ball shrink (`u ∘ ball parametrisation`, closure inside the compact
`u '' closedBall 0 R`) and the terminal theorem with the `M = E4, a = 0, S = {2e₀}` calibration.

## Round 11 update: TERMINAL THEOREM + CALIBRATION COMPILED

Official compile + author audit: **28 owned declarations**, standard three axioms, receipt
`coord/milestones/DS-010-FINAL/20261018T162921Z`.

* `exists_ball_subset_of_finite`: a finite subset of a cell's range lies in some `ball 0 R`
  (the bound via `Finset.sup` over `NNReal`).
* `shrink_cell`: from a cell through a finite set, `u ∘ β` with `β z = R • unitBall z`,
  `range β = ball 0 R`, hence `closure (range (u ∘ β)) ⊆ u '' closedBall 0 R` is compact.
* **`exists_precompact_open_cell_containing_finite`**: the contract's terminal statement —
  `∃ u : E4 → M, IsOpenEmbedding u ∧ (S ∪ {a}) ⊆ range u ∧ IsCompact (closure (range u))`
  for every finite `S` and `a` in a metric, E4-charted, contractible `M`.
* `e0`, `twoE0`, `twoE0_ne_zero` and **`calibration`**: the actual `M = E4`, `a = 0`,
  `S = {2e₀}` instance (both original points in one precompact open cell).

Remaining for the task: the contract's full completion ritual (a NEW empty target prefix, the
whole-source official compile with the exact command, all-owned stored-declaration audit, exact
loader/source hashes) and the independent review.  No acceptance is claimed.

## Round 12: completion ritual

Fresh empty prefix `final/objects`, exact contract command: **success** (one benign style warning,
no errors); source SHA256 `edabb137…`, object SHA256 `fe964563…`, Lean 4.35.0.  The author audit
(`DS-010-FINAL`, 28 owned declarations, standard three axioms) and the literal calibration are
recorded in `coord/handoffs/DS-010-PROOF-RECORD.md`.  No acceptance claimed; review is the gate.
