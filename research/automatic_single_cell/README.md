# Actual automatic single-cell admissible update

The theorem `AdmissibleDiagram.automaticSingleCell` in
`formal435/Poincare4D/AutomaticSingleCell.lean` constructs a new admissible
diagram with no retaining-cell, stretching-map, or inverse-image-cell-map
premise.

Inputs are the primitive diagram on the standard four-sphere, an actual outer
flat chart, a compact core strictly inside its unit open cell, regularity of
`d.s` on the whole closed cell via avoidance of its singular closure, and the
old relation / whole fiber rectangle containments in the desired relation `N`.
There is no old global fiber-diameter assumption. Given the displayed
rectangle, openness of `N` is not needed for this individual local operation.

The theorem returns the actual compact retaining region `U` and new diagram
`d'`. It proves:

- `U` is strictly inside the outer cell and contains the core in its interior;
- `d'.r = d.r` and `d'.relation ⊆ N`;
- the new left-only singular part is exactly the old part minus `U`, hence is
  a subset of the old part and misses the full compact core;
- on every protected base set disjoint from the outer cell, the target map
  agrees, its complete preimage set is unchanged, and the complete restricted
  relation is unchanged;
- the relation is pointwise unchanged over every source base point outside
  the outer cell.

The exact singular regularity is derived by `AdmissibleTopology`; actual
retaining/stretching geometry comes from `StretchingGeometry`; and the actual
new admissible structure, cell extension, singular identities, and common graph
come from `AdmissibleLocalReplacement`. No update-existence field is added to
`AdmissibleDiagram`.

Lean 4.35.0-rc3 builds the module with zero warnings. Its transitive axiom audit
reports only `propext`, `Classical.choice`, and `Quot.sound`. The independent
source-level scope audit is
`research/admissible-single-cell-semantic-audit.md`.

Finite disjoint-cell iteration and the alternating infinite construction remain
separate work; this is not a full Poincare proof or submission artifact.
