# Local replacement: verified formulas and exact remaining geometry

**Subsequent assembly update (2026-10-16):** The original input gaps below
describe the algebraic module's own scope. `FlatReplacementCellMap`,
`FlatSphereStraightening`, `InnerFlatCell`, `StretchingGeometry`, and
`AdmissibleLocalReplacement` now construct these maps and preserve the full
primitive admissible diagram. `AutomaticSingleCell` takes no assumed `U,i,j`.
Actual arbitrarily fine disjoint-cell selection is also proved. The remaining
connection is finite replacement iteration and then the infinite alternating
sequence; see `research/local-patch-assembly.md` and the current checkpoint.
These advances still do not prove the original Poincare benchmark.

`formal435/Poincare4D/LocalReplacement.lean` proves the local algebraic replacement of
Freedman 1982, Lemma 9.2, printed pp. 433–434, from **actual** maps `i` and `j`.
It does not assume the existence of `R'`, does not add an axiom, and does not use
`sorry`.

## Explicit construction

Let `r : X → Z`, `s : Y → Z`, `i : Z ≃ₜ Z`, and
`j : {x // r x ∈ B'} ≃ₜ {y // s y ∈ B}`.

- `s' y = i.symm (r (j.symm y))` when `s y ∈ B`, and `s y` otherwise.
- `R'` is the union of the old relation over the closed exterior of `B`, the
  graph of `j` over `U`, and the explicitly displayed relation
  `r (j.symm y) = i (r x)` over the closed annulus `B \ interior U`.

Closed blocks deliberately retain both formulas on a boundary. Closedness is
proved as a finite union of compact images; there is no assumed closed graph of
`R'`. The target boundary equation guarantees continuity of `s'` and the base
identity `r x = s' y` for every `(x,y) ∈ R'`.

`exists_localReplacement` constructs witnesses with closedness, continuity,
surjectivity of the new base map, both full projections, the base identity,
containment in the prescribed neighborhood, and the epsilon bound on all right
fibers. The bound is derived from the unchanged exterior, singleton core, and
small old fibers on the annulus.

## Exact geometric inputs not yet constructed

The theorem takes these geometric inputs explicitly; they are not consequences
of merely having a closed relation and two surjections:

1. Closed actual cells `U ⊆ interior B` and `B'`, with the desired old-fiber
   estimates on the exterior and on `B \ U`.
2. An actual stretching homeomorphism `i` fixing `U` pointwise and satisfying
   `i '' B = B'`.
3. An actual inverse-image-cell homeomorphism `j` of the displayed subtype
   spaces. Its target-boundary extension equation is
   `r (j.symm y) = i (s y)` for `s y ∉ interior B`.
4. On `U \ interior U`, every old `r`-fiber is a singleton. This is the exact
   boundary regularity used to show the new inner inverse-relation fibers are
   singletons.

The missing *geometry* remains Freedman's production of the tame cells and
stretching map, separation after perturbing `i`, proof that `r ⁻¹' B'` is a tame
cell by generalized Schoenflies, and extension of the prescribed boundary
homeomorphism to `j`. The current patching lemma does not turn these into an
opaque replacement-existence assumption.

Subsequent `LocalReplacementSingular.lean` now proves the exact singular-value
formula and all three partition identities, and constructs actual core and
protected-region homeomorphisms. `CellBoundaryExtension.lean` constructs the
interior extension from actual cell parameterizations and a prescribed boundary
map; `FlatCellSelection.lean` constructs regular inverse-image boundary lifts.
These do not yet identify all the boundary subspaces or maintain the full new
admissible diagram.

`MutualSeparation.lean` and `PerturbationMargins.lean` additionally prove a
two-direction closure-separating perturbation while preserving compact
containment in the interior of its **new** image cell. `RetainedExpansion.lean`
constructs a stretching map for concentric cells in one specified whole-space
chart containing the compact obstacle. Its hypotheses have not been supplied
for arbitrary cells of the intended diagram.

Further work for the full Lemma 9.2 must assemble the actual cell geometry,
all new admissibility properties, and finitely many local cells. These local
results do not resolve the four-dimensional Poincare benchmark.

## Verification

Lean: `leanprover/lean4:v4.35.0-rc3`, frozen project dependency.

`lake build Poincare4D.LocalReplacement` passes. The separate audit
`research/LocalReplacementAxiomAudit.lean` checks the major constructions and the
assembled existence theorem; every checked theorem depends only on `propext`,
`Classical.choice`, and `Quot.sound`.
