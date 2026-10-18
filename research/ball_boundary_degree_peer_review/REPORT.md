# Independent review: ball and normalized boundary degree

Reviewer: root. Author: cell_stretching. The complete 115-line source and the
relevant definitions of relative ball degree, sphere degree, the closed-ball
fundamental class and connecting-map naturality were read independently.

The terminal theorem quantifies over every natural dimension, center, positive
radius and actual continuous map on the closed ball, with nonzero values on the
whole boundary. It assumes no degree equality, homotopy class, finite zero set,
differentiability or formalization-specific recognition hypothesis.

The new boundary homeomorphism is exactly the reference's positive affine
parametrization. Its public inverse-homology formula is proved definitionally.
Contractibility is constructed from the convex ball and its center, not imported
as an additional hypothesis. The homology-morphism equation follows genuine
connecting-map naturality; applying it to the same sphere generator gives the
integer equality with no change-of-generator sign choice. The normalized map
has its actual radial formula proved separately.

Independent fresh compilation and all 11 public axiom queries passed on official
Lean 4.35.0, with no source diagnostics or warnings and only the standard three
axioms. The 4,619 actual source dependencies and checker/configuration hashes
were unchanged. See `evidence/verification.json`; author objects were not used
for the reviewed source. The gate certifies this new source against the checked
reference environment, not a fresh build of every transitive reference module.

This proves the ball-to-boundary degree bridge. The circle winding comparison,
preferred framing, relative Casson standardness and original theorem remain
separate obligations.
