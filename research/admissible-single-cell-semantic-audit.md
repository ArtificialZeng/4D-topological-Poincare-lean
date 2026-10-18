# Independent semantic audit: admissible single-cell update

Reviewed the final source contracts and proof connections in
`FlatReplacementCellMap`, `InnerFlatCell`, `AdmissibleTopology`,
`AdmissibleDiameter`, `AdmissibleTranspose`, `AdmissibleLocalReplacement`,
`LocalReplacementCommonGraph`, and the assembled `AutomaticSingleCell`.
No semantic scope error or hidden replacement-existence premise was found in
these reviewed interfaces.

This source-level semantic audit is separate from the compiler and axiom
checks. `AutomaticSingleCell` builds with Lean 4.35.0-rc3 and zero warnings;
its independent axiom audit checks the transitive theorem dependency.

## Actual cell map and boundary extension

The entire small base cell is explicitly required to avoid the closure of
`SingularValues s`; regularity of only its center is not substituted for this.
Thus `s` restricts to an actual homeomorphism on its whole preimage cell.

The expanded actual chart boundary misses the closure of `SingularValues r`,
because that closure is strictly inside the expanded cell. This is the stronger
boundary premise needed to derive a completely regular collar band. The source
inverse-image disk is consequently constructed by the proved regular-collar
Schoenflies result, with the already supplied source-sphere homeomorphism.

The prescribed actual boundary map is lifted through the regular boundary
preimages, converted to coordinate boundaries, and extended by the previously
proved radial Alexander extension. The target exterior-edge condition is
proved in the actual chart coordinates. The map `j` and its inverse boundary
identity are conclusions of this construction, not opaque inputs.

## Compatible inner cell and stretching geometry

The compact core lies strictly in the actual open outer cell. A radius is
chosen containing the full compact core. Boundary avoidance moves the actual
inner sphere with support in the outer open cell minus that core, so the core
and the outer cell are retained. The same modified whole-space chart describes
both the inner cell and the original outer cell.

Only the actual obstacle, not its potentially non-flat closure, is cleared
from the inner sphere. This is exactly what the later boundary-singleton and
common-part separation proofs require. The whole singular closure is handled
separately by the global puncture chart and retained expansion. Compact
containment in the expanded image is preserved by the proved perturbation
margin, and fixation of the retaining cell is an actual support condition.

## Intrinsic singular topology

The source singular set and full singular union are reconstructed from the
primitive left-only, right-only, and common parts. Regularity of their unions
uses the recorded mutual closure separation, not mere disjointness.

The left-only part is proved disjoint from the closure of the entire target
singular set. The large source-fiber values in that left-only part form a
compact set using the proved large-fiber compactness and separation from the
common part. The local open rectangle cover also explicitly avoids the target
singular closure. No pointwise regularity is promoted to whole-cell regularity
without the additional open-neighborhood selection.

## New common region and exact graph

The new common set is the protected old common part union the retained
left-only core. Actual homeomorphisms on these two pieces are glued using their
proved relative clopen decompositions. The relation's base identity forces
related points into the same piece; the two established graph identities then
prove the graph identity on the complete new common region. A whole-region
homeomorphism or graph identity is not assumed.

## Diameter criterion

A relation fiber over a common singular value is an actual singleton: base
compatibility puts every related source point in the common inverse image,
and the exact common graph identifies it with the inverse homeomorphism value.

Outside the common region, any two related points at distance at least
`delta > 0` would produce a large source-fiber value in the left-only part.
The final test therefore needs only disjointness of that left-only part from
the large-value set. The strict bound follows from `delta < epsilon` (or the
half-scale choice). The code does not assume small source fibers over the
common part, and it does not impose a global old-fiber bound on a local update.

## Actual transposition

Transposition swaps the two sphere spaces and continuous surjections, reverses
the actual relation, and uses the actual inverse common homeomorphism with the
intersection order adjusted by subtype homeomorphisms. Both full projections,
closedness, base compatibility, regularity, separation, and the exact common
graph are maintained. No symmetry operation is an assumed future step.

## Assembled single-cell scope

`automaticSingleCell` is restricted to the already standard diagram sphere on
all three sides. It derives the regular singular inputs from the primitive
diagram, constructs the retaining cell and stretching map internally, and
constructs the new admissible diagram through `localReplacement`.

It proves that `r` is unchanged, the relation stays in the prescribed enclosing
relation, and the new left-only part is exactly the old left-only part minus
the constructed retaining cell. Therefore it avoids the supplied compact core
and is a subset of the old left-only part. Every protected base region disjoint
from the outer cell has the same target preimage and the same restricted
relation; the relation is also unchanged pointwise on the entire source-side
exterior of that outer cell.

The single-cell operation assumes no actual retaining cell, stretching map,
cell-map extension, or global fiber-diameter estimate. It still does not itself
assemble a finite disjoint-cell iteration, produce the alternating infinite
relation sequence, prove the complete sphere shrinking theorem, or identify an
unknown four-manifold with S4. Those remain separate requirements of the full
benchmark objective.
