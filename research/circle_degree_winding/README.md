# Actual degree, native winding and signed intersection count

Two frozen sources, 11 public declarations, complete the general integer
comparison needed by the existing single-kink normal-graph calculation.

`CircleDegreeWinding.centeringHomotopy` is a genuine jointly continuous
homotopy from any circle map rho to rho minus its actual value at zero. It
uses one fixed real representative of that value, not a continuous global
choice of circle lifts. Its conjugate through any circle/sphere homeomorphism
preserves sphere degree. The based degree theorem and native winding's
proved translation/cast invariance then give `degree_eq_native_winding`
without a target-basepoint assumption or an orientation assumption on the
conjugating homeomorphism.

`boundarySphereDegree_eq_winding` and `normalIndex_eq_boundaryWinding` apply
this result to the literal complex field's positive radial boundary. The
latter requires the previously specified continuous field, nonzero boundary,
finite zero set and nondegenerate real derivatives at all zeros. It assumes
no desired equality or homotopy.

`BoundaryWindingFormula.normalAngle_boundaryMap` proves that the angle of
the actual bounded push-off's entire boundary is exactly that phase map.
`boundaryWinding_eq_actual_normalWinding` compares the complete actual paths,
including their original target basepoint. Consequently
`signedCount_eq_actual_normalWinding` proves

```
actual signed count = actual boundary normal winding + (negative ? -2 : 2).
```

This applies to every bounded continuous normal field in the specified
single-kink whole-hole-constant class with finite regular zeros and nonzero
boundary. The reference normal may be any nonzero complex value. There is
no positive-real or common-boundary-basepoint premise.
`signedCount_zero_iff_winding` proves both directions: the actual count is
zero exactly when that native winding is `negative ? 2 : -2`.

Official Lean 4.35.0 author gate: all eight raw dependency sources, both new
sources and all 11 public axiom queries freshly compiled; zero diagnostics
and warnings, only the standard three axioms, 5,394 actual source dependency
hashes and all checker/configuration hashes unchanged. See
`evidence/verification.json`. Independent peer evidence is maintained in
`../circle_degree_winding_peer_review/`.

This completes the arbitrary-integer formula for this concrete normal-graph
class. It does not identify the parent's Kirby zero framing, establish
invariance under arbitrary ambient perturbations, or prove relative Casson
standardness or the original Poincare endpoint.
