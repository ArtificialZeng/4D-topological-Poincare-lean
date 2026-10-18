# Complex normal index and its actual boundary sphere degree

The frozen `ComplexBoundaryDegree.lean` provides 14 public declarations.
For every positive radius and complex field continuous on its closed disk,
with nonzero boundary, `ballMap` is the literal field transported by
`Complex.orthonormalBasisOneI.repr` on both sides. The normalized boundary
sphere map is the actual value of the field at the positive radial boundary
parameter, normalized by its norm.

Under a finite zero set and differentiable, nondegenerate real derivative at
every zero, `normalIndex_eq_ballDegree` consumes the reference finite local
degree sum and the already checked determinant comparison.
`normalIndex_eq_boundarySphereDegree` then consumes `BallBoundaryDegree`.
Neither equality is supplied as a premise.

`circleCoordinates` composes the existing period-one phase coordinate with
the reference complex/Euclidean unit-circle homeomorphism. The same repr is
used at both ends. `boundaryAngle_apply` proves at every parameter theta that
the conjugated boundary map is the phase of the literal
`f (r • (phaseCoordinate theta : ℂ))`. The base value may be arbitrary.
`boundaryWinding` is Mathlib's native winding of the actual mapped positive
circle loop, based at that actual target value.

Author fresh source plus fresh raw `BallBoundaryDegree` compilation and all
14 public axiom queries passed on official Lean 4.35.0, zero diagnostics and
warnings, standard three axioms only. All 5,336 actual source dependency
hashes and checker/configuration hashes remained fixed. The independent
geometry_replacement review also passed. See `evidence/verification.json`
and `../complex_boundary_degree_peer_review/REPORT.md`.

This source does not yet assert degree equals native winding; that is the
separate `circle_degree_winding` consumer. No geometric preferred framing
or original Poincare endpoint is claimed here.
