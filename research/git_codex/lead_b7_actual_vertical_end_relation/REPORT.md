# Original B7 vertical end relation

The two ends of the original signed torus cylinder induce the same model torus loop through their respective labelled gluing maps, up to vertical conjugation in the actual positive boundary. The outside path brings both loops to one outside basepoint. The resulting based conjugator is the path class that travels up the cylinder and returns through the outside.

For a cylinder phase `(x,y)`, the false outside mark is `(R • x, r • y)`. The true outside mark is `(R • planeTwist b y, r • planeTwist b x)`, where `planeTwist` is the original sign-dependent identity or complex conjugation. Both ends use the original `attachOutside` and `outsideToPositive`. The pointwise equalities from `boundary_coherence` let the cylinder homotopy end exactly at those maps.

- `verticalEndSquare` applies the Mathlib path naturality square to every model torus loop and the actual fixed-phase vertical path.
- `originalVerticalEndBasedRelation` closes the comparison for every model phase using `verticalOutsideConnector`. Its range lies in the original outside.
- `matchingVerticalEndBasedRelation` uses the actual common-normal-phase connector at every phase `(z, twistPhase b z)`. The two literal rim marks coincide there, with their distinct original labels retained.
- `environment/supplier-bindings.json` records the accepted original cylinder at `a134b0dcbc`, the original outside paths at `6d8af1eaa5`, and the Mathlib source and object for the homotopy square.

The two-object van Kampen comparison can consume this relation directly on the original cylinder and its outside endpoints. The full group presentation still needs that comparison.

## Verification

Official Lean 4.35.0 compiled both proof modules and the audit within 240 seconds, 8 GiB RSS and eight million heartbeats per module. The audit checked 11 exact types, eight supplier origins in the proof closure, 44 owned declarations and 40,340 declarations in the dependency closure. The only axioms are `Classical.choice`, `Quot.sound` and `propext`. The three final source-bound receipts and hashes are in `EXIT.json`. Each completed without warnings.
