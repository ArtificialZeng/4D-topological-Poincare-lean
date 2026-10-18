# Flat-cell neighborhood bridge

`formal435/Poincare4D/FlatCellBasis.lean` defines `HasFlatCellNeighborhoods A`
using exactly these explicit geometric data for each p∈A and open neighborhood U:

- an open embedding φ: ℝ⁴ → X of the **entire** Euclidean space;
- p∈φ(ball(0,1));
- φ(closedBall(0,1))⊂U;
- A disjoint from φ(sphere(0,1)).

The entire-space embedding provides an exterior collar around the unit closed
cell; no ambient homeomorphism, avoidance move, or shrinking conclusion is
included in this property.

## Proven scope

For **every closed subset C⊂A**, this property implies `HasClopenCellBasis C`.
The ambient space need only be a topological space for this strongest local
bridge; it need not be Hausdorff, metrizable, or compact. In a Hausdorff ambient
space, compact C is closed, giving the requested compact-subset statement.
In particular the theorem applies directly when A itself is closed (or compact
in a Hausdorff ambient space).

The proof uses the unit sphere's avoidance to identify
`C ∩ φ(ball(0,1))` with `C ∩ φ(closedBall(0,1))`. The latter trace is compact,
because C is closed and the parameterized closed ball is compact.
`OpenPartialHomeomorph.univBall` reparameterizes the open unit ball by all of ℝ⁴,
producing the actual full-domain open embedding required by `HasClopenCellBasis`.

## Honest remaining boundary

No equivalence between this explicit flat-neighborhood condition and every
literature definition of a tame zero-dimensional subset has been proved.
No theorem here establishes such neighborhoods for a specific singular-value set.
These are geometric input bridges, not the original four-dimensional Poincaré theorem.

## Validation

`lake build Poincare4D.FlatCellBasis` exits 0 under Lean 4.35.0-rc3.
All five public theorem declarations have transitive axioms limited to
`propext`, `Classical.choice`, and `Quot.sound`; source contains no `sorry` or new
axiom declaration. See `build.log`, `axioms.log`, `AxiomAudit.lean`, and
`verification.json`. Existing source modules and aggregate files were not edited.
