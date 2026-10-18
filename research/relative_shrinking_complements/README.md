# Actual complement and puncture restrictions

The completed relative sphere shrinking theorem gives approximating actual
homeomorphisms agreeing with f over a closed regular target set C. This module
first proves that their **whole** preimage of C equals the original preimage:
for any new preimage point, surjectivity of f finds an old point over the same
value; exact agreement and injectivity of the homeomorphism identify the two.
Consequently the actual homeomorphism restricts to a homeomorphism of the
complements, with the inherited sphere-metric approximation bound.

For a singleton target q with the explicitly supplied full fiber equality
`f preimage {q} = {p}`, regularity over q is proved from that equality. The
completed relative construction then gives actual punctured-sphere
homeomorphisms. The source and target remain explicitly standard spheres;
no homotopy sphere is identified with a sphere by this restriction, and no
Casson handle quotient is silently supplied.

The bound is in the original sphere metric. It is not asserted to be a
uniform Euclidean-metric estimate after stereographic projection.

Lean 4.35.0-rc3 build and four public axiom queries passed without warnings.
Only the standard axioms `propext`, `Classical.choice`, and `Quot.sound` occur.
The first elaboration attempt and its two membership-transport corrections
are retained as `attempt1-build.*`; `build.*` and `axioms.*` are the final
successful checks. Source SHA-256: `d792ac712c749ff76c68ddbcb5c2d0957b131c068a2ea883f06c28d3af929c94`.
The relative-shrinking author independently checked the complete-preimage
argument, actual complement restriction, singleton regularity and metric scope;
no semantic blocker was found, and no proof source was changed by that review.
