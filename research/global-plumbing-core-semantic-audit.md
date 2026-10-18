# Independent audit of the actual global plumbing core

Verdict: pass for the stated continuous disk map, exact double fiber, boundary
marking, and range comparison. The reviewed source is
`formal435/Poincare4D/GlobalPlumbingCore.lean`, SHA256
`67764d5d7e3a98c07d3997de896d4c35baece8eaccfe1613a02e71488dd06ebe`.
The reviewer did not author or edit this module. Its complete source, including
the final range comparison, was read independently of the author's audit.

## Actual source and piecewise map

The source is the literal closed radius-three disk in the complex plane.
The three pieces are the outside disk with the two open holes removed, and
the two closed radius-one-quarter disks centered at +1 and -1. Each piece
is proved closed in the actual source, and they are proved to cover it. The
two closed hole disks are disjoint by the explicit separation of their
centers. The overlap of the outside piece and a hole disk is exactly its
radius-one-quarter circle, rather than an unspecified attaching subset.

On the outside piece the map is the actual global outside inclusion with
zero normal coordinate. On each hole it is the actual local axis inclusion
composed with translation by that hole's center and the actual global local
inclusion. The second local axis uses the signed second quotient chart; it
is not replaced by an unrelated second Euclidean copy. Its physical
realization includes the actual swap and conjugation.

On each overlap, the zero-normal instance of the actual inner-port quotient
coherence is exactly the equality of these maps. `continuous_core` applies
closed-piece pasting to these actual formulas and covers the entire source.
It assumes no pre-existing global core map or regular-neighborhood theorem.

## Exact fibers and marking

The actual local physical realization is injective. On the same axis it
gives injectivity; between the two axes its two coordinate equations force
both axis parameters to be zero. Thus the only cross-axis collision is the
pair of hole centers. The signed twist is explicitly canceled using its
injectivity, not erased from the comparison.

Cross-piece collisions between an outside point and a local-axis point are
analyzed using the actual adjunction's collision criterion. Any such equality
must come from one actual port. The coordinate comparison identifies that
port with the correct hole and recovers its source base point. Consequently
the source points agree, even along the seams. It does not introduce extra
outside-to-axis identifications. Exhausting the actual three source pieces
then gives `core_eq_iff`: equal source points or the two hole centers in
either order, and all three cases really give equality.

The outer circle is in the outside piece, so `core_outerCircle` is exact
pointwise agreement with the retained outer marking at zero normal
coordinate. No boundary homeomorphism or framed equivalence is inferred
merely from that equality. Compactness of the actual image follows from
continuity of the actual disk map and compactness of the source.

## Range comparison and scope

The final `range_core` is the exact union of the outside zero section's
global image and the physical local axes' global image. The proof establishes
surjectivity of the translated hole coordinate map using actual source
points in the radius-three disk. Conversely, the local cross's norm bounds
put each axis point in the required small disk. The second axis is recovered
with the inverse signed twist, so the comparison includes every actual
axis point with the correct parametrization.

This is sufficient to identify a separately proved global geometric
retraction's target with the actual disk image. It does not itself supply
that retraction, an ambient compression, a manifold atlas, a rounded
boundary, a zero-framing comparison, or a Casson tower. The source disk map
is continuous; smoothness at the piece seams is not claimed.

## Independent verification

An independent direct Lean 4.35.0-rc3 source check exited 0 with an empty
diagnostic log. Seven independent queries checked continuity, exact fibers,
the outer boundary identity, image compactness, full range equality, axis
coverage, and cross-piece source recovery. Each exited successfully and the
only observed axioms were `propext`, `Classical.choice`, and `Quot.sound`.
The reviewed source and both recorded direct source dependencies retained
their hashes throughout. Exact commands, hashes, and raw logs are in
`research/global_plumbing_core_semantic/`.
