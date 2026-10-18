# Independent finite-kink physical boundary and compatible-atlas review

**PASS.** All four complete sources were read independently and freshly
compiled, without author or canonical source edits. The boundary gate ran
only after the independent atlas gate passed. It used those **fresh peer
atlas objects**, whose hashes were checked before and after; it excluded
both author research object directories from `LEAN_PATH`.

All four expected source hashes are recorded in `freeze-input.json` and
`verification.json`. The final terminal `FiniteKinkBoundaryAtlas.lean` SHA
is `1641ac68255754125c3d094c503b655fa2a9262efeb5c5109db86e6e20fdd798`.

## Complete physical boundary

`FiniteKinkBoundaryDefs` defines actual predicates on representatives:
the local physical lateral boundary, and the outside complement of
`baseNorm<outerRadius n ∧ normalNorm<r`. Its outside predicate is proved
equivalent to `baseNorm=outerRadius n ∨ normalNorm=r`, using the actual
closed-disk bounds. At every one of the `2*n` complete port faces, both
predicates are proved equivalent to `normalNorm=r`. The base of a port is
strictly inside the outer disk by the explicit center/radius estimates.
Thus these predicates agree on the entire gluing trace, including its
normal-disk edges; this is not an assumed boundary or normal-form field.

The generic proved marked-adjunction theorem then gives the exact quotient
preimage `inl '' localBoundary ∪ inr '' outsideBoundary`, and the full
local- and outside-inclusion membership iff statements. These equations
account for every quotient representative, not merely a selected one.
Closedness is derived from the actual closed representative predicates.
The seams with normal norm less than `r` are correctly excluded from the
retained boundary, whereas seam normal edges are included.

## Whole-source normal-coordinate identification

`FiniteKinkBoundaryLocal` transports genuinely compatible old charts
through the actual common annular quotient. On every local representative
the actual local boundary iff is used. On every annular outside
representative both old and new bases have strictly smaller norm than
their outer radii, so both boundary predicates reduce to the same unchanged
normal-coordinate condition. This proves `common_boundary_iff` for all
points of the common space before compatible charts are transported.

`FiniteKinkBoundaryOutside` checks both actual off-trace window families.
For the inner translated windows the two base norms are strictly interior,
so the boundary criterion again reduces to the unchanged normal disk.
For the outer windows it uses the actual positive scaling to prove
`oldBaseNorm=3 ↔ newBaseNorm=outerRadius n`; normal coordinates stay exact.
The complete disjunction of the two faces is therefore preserved, including
the outer/normal corner. The full window-domain iff is composed with the
old compatible chart's whole-source property; no center-only equation is
substituted for that property.

`FiniteKinkBoundaryAtlas` proves exhaustive compatible chart coverage by
actual quotient induction, with the same on-trace, inner-free and outer
cases as the atlas batch. Its chosen charts satisfy
`chosenChart_normal_zero_iff sign x y hy` for **every** point `y` in the
entire actual source of the selected chart at `x`. This yields the exact
Mathlib manifold-boundary and manifold-interior equations under the
explicitly installed `FiniteKinkBoundary.chartedSpace`.

That compatible atlas is an independently chosen C0 atlas on the same
actual topological space; the equations explicitly install it. They are
not silently claimed as proved normal-coordinate formulas for the earlier
arbitrary choices in `FiniteKinkAtlas.chartedSpace`.

## Zero-kink and mathematical scope

All contracts quantify over arbitrary `n` and arbitrary `Fin n→Bool`, with
no positive-count assumption. For `n=0`, local and trace sigma-types are
empty, so all relevant trace obligations are vacuous, while the outside
predicate retains both actual product-disk faces. The inner and scaled
outer windows still give complete coverage, including their corner.
Thus neither the boundary set nor its atlas relies on an unavailable
local index in the zero-kink case.

The result is an actual physical boundary and compatible H4 topological
atlas for this finite quotient. It does not assert a preferred framing,
smooth structure, standard handle pair, free-group basis, finite-tower
manifold theorem, infinite Casson tree, Casson standardness, or the final
Poincaré homeomorphism.

## Reproduction and evidence

First run the independent atlas gate, then the boundary gate:

```text
python3 research/finite_kink_atlas_peer_review/verify.py
python3 research/finite_kink_boundary_peer_review/verify.py
```

Official Lean 4.35.0 freshly compiled all four complete boundary sources
with empty diagnostics. All **44** public constants were queried from
`evidence/AxiomAudit.lean`; only `propext`, `Classical.choice`, `Quot.sound`
were reported. There are no warnings, forbidden proof tokens or unresolved
imports. The exact final source freezes match.

The independently parsed closure and the author's frozen manifests are
recorded separately. Their union has **5,944** tracked files, all unchanged
before and after. This checks source stability rather than claiming every
dependency was independently rebuilt. All boundary sources and all four
atlas sources used in this gate are fresh independent objects. Exact
commands, raw logs, all queries, environments and object/source hashes are
recorded beside `verification.json`.
