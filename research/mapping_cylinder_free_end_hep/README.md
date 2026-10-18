# Actual mapping-cylinder free-end HEP and child outer-marking HEP

Frozen source `formal435/Poincare4D/MappingCylinderFreeEndHEP.lean` SHA-256:
`023ae37679bd8c6dfed999d0a700f9809108684bd1144694280110893c8fa5df`.
Official Lean 4.35.0-rc3 build passes (2547 jobs, zero warnings). The complete
32-public-declaration audit uses only propext, Classical.choice, and Quot.sound.
All seven tracked source hashes, including the reference BallPrism,
MappingCylinder, and ClosedCover sources, stayed fixed. No frozen source or
aggregate was changed.

An explicit interval prism is obtained from the proved real ball-prism
retraction via u -> 2u-1. Its output position returns to I by (v+1)/2; its
output time is multiplied by that new position. This fixes the whole bottom,
fixes the right side, and collapses the left side onto its bottom endpoint.
The image has time=0 or position=1. Every map and continuity assertion is
constructed and proved, without an assumed cofibration or NDR structure.

The actual mapping-cylinder quotient consequently descends the product
prism and the constant-bottom original-space branch. The exact old seam
identity is proved. `prismRetract` is jointly continuous, has image in the
actual bottom/free-end union `prismLocus`, fixes that whole union, and is
idempotent. `prismRetraction` packages the actual continuous retraction into
that subspace.

`exists_homotopy_extension` proves the full ordinary HEP at the free end of
a mapping cylinder of an actual closed embedding f. Its inputs are an
arbitrary target space Y, a continuous bottom map k, a continuous prescribed
free-end homotopy H, and their exact time-zero agreement. The actual closed
free-end embedding provides the two closed pieces of prismLocus. Compatible
pasting there, composed with the explicit prism retraction, gives the
continuous extension, its exact bottom values, and its exact whole side.

`exists_child_outer_homotopy_extension` transports this construction through
the already proved ChildOuterCollarAbsorption homeomorphism, whose free end
is exactly the actual child outerMark. It therefore gives ordinary HEP for
the actual retained outer solid torus in the actual child plumbing space.
No HEP, retraction, or gluing-equivalence conclusion is a constructor field.

This does not yet prove the relative parameterized HEP that fixes both
endpoints of an additional path parameter. Choosing target C(I,Y) alone
does not supply that extra endpoint condition. It also does not on its own
prove ordinary-pushout homotopy invariance, an actual child-inclusion
homotopy equivalence, finite-stage manifold recognition, a framing
comparison, or the original four-dimensional Poincare endpoint.
