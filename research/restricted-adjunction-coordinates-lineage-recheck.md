# Restricted adjunction coordinates: frozen-source recheck

PASS. Frozen source SHA256:
`103ac71128015918e0e2ce730b02a4b163cd5ce2644c3bbd3894dbf16c85a0b9`.
No source was edited. Canonical evidence for this recheck is exclusively
`restricted_adjunction_coordinates_lineage_recheck/verification.json`.

This reviewer supplied an earlier draft of the core localization proof.
This report re-reads the final source and independently recompiles the
source and all public axiom queries; it is **not** an independent-author
referee audit. The separately authored peer review uses a different folder.

The final proof was read in full. No logical or scope defect was found.
The representative descent uses both pointwise seam equations and actual
target adjunction coherence. Injectivity treats all four representative
branch combinations: same-branch injectivity comes from the original
attaching-map and coordinate-map injectivity; cross-branch equality supplies
an original seam parameter, its child trace lift, and then the other exact
source coordinate. Source adjunction coherence is the resulting equality.

`lift_representative` covers **every** original representative of a point in
the coordinate image. Its two cross-branch cases use the two different trace
liftings. It therefore does not ignore a second representative lying outside
the proposed coordinate pieces. Its conclusion proves the full-preimage
equality for every coordinate subset, in the entire original disjoint union.
For the whole source this gives actual saturation.

For an open coordinate subset, the source quotient-map preimage is open.
The sum of the actual open coordinate embeddings maps it to an open set.
The full-preimage equality and the actual original quotient topology imply
that the coordinate image is open. Together with continuity and the separate
injectivity proof this yields the open embedding and the actual inverse on
its range. No assumed saturation, local inverse, or manifold field occurs.

Both range-lifting helpers correctly recover source-coordinate equalities
using commutation and coordinate injectivity. Their range versions still
require a lift of **every** original attaching parameter encountered by
either coordinate chart. No injectivity of the seam parameter map is used.

The hypotheses are explicit: original attaching-map injectivity, actual
open embeddings on both coordinate pieces, both seam equations, and both
complete trace-lifting conditions (or the specified range versions).
Closedness, compactness, Hausdorffness, intrinsic boundary identification,
framing, and a manifold of the quotient are neither hidden assumptions nor
conclusions. Plumbing consumers must prove the geometric trace conditions.

Fresh official Lean 4.35.0 source elaboration produced no diagnostics; all
15 public axiom queries use only `propext`, `Classical.choice`, `Quot.sound`.
Six source/dependency hashes agree before and after the check.
