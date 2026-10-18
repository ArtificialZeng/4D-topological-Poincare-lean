# Independent review: the actual strong end-control consumers

Accepted on 2026-10-17 after root read both complete source bodies and rebuilt
both frozen sources in a separate output directory with official Lean 4.35.0.
The author did not perform this independent acceptance.

## Exact result and choice of witnesses

`exists_actual_strong_controlled_ends` takes the original homotopy equivalence
to Sphere4 and a point p. It selects `exists_actual_both_strong_deformations`
exactly once. Its output retains that cap U, its actual closed disk embedding
and chart, the SAME CappedCylinder U, both retractions r,s and their exact
retraction identities, and the SAME two `HomotopyRel` witnesses R,S.
Each witness runs from the identity of W to its respective inclusion composed
with its retraction, fixes its entire respective end, and is proper as a map
on the whole time cylinder. No equality between separately selected caps is
assumed.

Contractibility is transferred from the actual puncture along the bottom
homotopy equivalence obtained from r, the bottom inclusion, R reversed, and
the exact retraction identity. Simple connectivity follows from
contractibility. Simple connectivity at infinity of W is transported from
the actual puncture using proper domination. For the top end, the exact
identity s composed with top supplies a constant-in-time proper homotopy;
properness is the compact-time projection theorem. These transports do not
alter either R or S in the returned result.

The simultaneous exhaustion theorem is applied to R and S in their original
id-to-retraction direction, with all required properness and three infinity
conditions proved above. Its five StepControl clauses refer to these same
maps and the same W. Local compactness and countability are supplied from the
original manifold and puncture constructions. The resulting cap is nonempty;
no contradictory codimension premise or added geometric certificate occurs.

`exists_actual_strong_smooth_controlled_barriers` adds an explicit compatible
smooth atlas c on the unchanged puncture topology. It calls the preceding
theorem once, then the GENERIC smooth barrier refinement on its chosen U,E,R,S.
It retains the complete tuple, both relative homotopies, both exact identities,
all original controls and all refined controls. Its smooth compact superlevels
use threshold 1/2. Only frontier CONTAINMENT in that level is claimed; neither
regularity nor a regular frontier atlas is asserted by these two sources.

## Independent verification

The two source hashes are pinned in `verify.py` and agree with the author
freeze. The two complete compilations have exit 0, zero diagnostic bytes and
zero warnings. Both public declarations were independently enumerated and
queried; they depend only on `propext`, `Classical.choice`, and `Quot.sound`.
There are no other public declarations, private helpers, placeholder proofs,
new axioms or unsafe declarations in these sources.

The audit resolves 6,181 actual source headers, including implicit Init, and
6,179 reused objects. All 31 research prerequisites come from accepted
independent review outputs with matching source hashes and successful recorded
compile commands. No object from the new author's build is on the independent
search path and no fallback object for either new module exists there.
All 12,443 tracked source, selected object, configuration and evidence hashes
are unchanged across the rebuild. Exact commands and results are in
`evidence/verification.json`; process session 33709 completed with exit 0.

## Scope

This closes the integration of the actual end-fixed deformations with the
existing five-condition exhaustion and conditional smooth-barrier construction.
It does not prove existence of a compatible smoothing, a global proper Morse
function, the required handle operations, a proper product, Casson standardness,
DET, or the original four-dimensional Poincare theorem. No submission or
verification with a compiler newer than the recorded Lean 4.35.0 is claimed.

`full_original_theorem_proved = false`; `submitted = false`.
