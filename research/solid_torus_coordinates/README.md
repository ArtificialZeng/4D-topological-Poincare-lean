# Actual outer solid-torus coordinates

`SolidTorusCoordinates.lean` supplies the actual positive-radius sphere coordinate homeomorphism to `loopCircle`, its explicit `3 • exp(2πt)` inverse, an actual positive disk-scaling homeomorphism with full normal coordinate, and the product homeomorphism from the child's exact `OuterTorus` to circle times a disk of any positive radius. The core equation retains the actual `normalZero` marking. The actual closed-cell-boundary homeomorphism agrees pointwise with the existing core disk's `boundaryParameter` followed by the same sphere circle coordinate.

Frozen SHA-256: `51b9910812d1079db06a5d10340a2ea1c8c30a8b7e37387d7fa8d5ee50c449fe`. Lean 4.35.0-rc3 build: 3417 jobs, zero warnings; all 12 public axiom queries use only the standard three axioms. Independent review: `research/solid-torus-coordinates-semantic-audit.md`.

This is an actual parameter identification. It does not compare either normal product with a prescribed zero longitude.
