# Actual phase-circle and positive-radius angular coordinates

`formal435/Poincare4D/BoundaryPhaseCoordinates.lean` supplies shared concrete coordinates for the lateral and seam boundary flowbox constructions. It imports only reference Mathlib material and changes none of the existing 92 frozen project modules or aggregates.

`Phase` is the literal unit sphere `sphere (0:Complex) 1`. `phaseCircleHomeomorph` identifies it with Mathlib's `Circle` by the identity on the underlying complex number, with both continuous directions proved. The independent compatibility example in `AxiomAudit.lean` also checks that this `Phase` is definitionally the same type as `LocalPlumbingBoundary.Phase`.

For `r>0`, `sphereScale r hr` is an actual homeomorphism from `Phase` to the radius-`r` sphere. Its forward map is `z↦r•z`, and its inverse is `z↦r⁻¹•z`. Norm bounds, inverse identities, and continuity are all proved, including the positivity needed to cancel the radius.

The real coordinate source is `AngleWindow = Ioo (-pi) pi`. For every center `c`, `phaseWindow c u` has actual complex value `Circle.exp (c+u)`. The module proves `isOpenEmbedding_phaseWindow c`. Continuity follows from the actual exponential; injectivity follows by canceling the center and using the true argument identity on the open angle interval. Openness uses the actual local-homeomorphism theorem for circle exponential, together with the open inclusion and translation of the source interval. No global continuous argument is assumed.

`centeredArgument c z` is the explicit formula `arg(exp(-c)*z)`. It recovers the input `u` on the actual window. `phaseWindowHomeomorph c` is the resulting actual homeomorphism to that window's actual image. Its inverse is proved equal to this centered argument, and that formula is proved continuous on the image. The continuity claim is deliberately restricted to the actual image; it is not asserted on the whole circle.

`radiusWindow r hr c` composes the actual phase window with positive-radius scaling and is an actual open embedding into the radius-`r` sphere. Its exact complex formula and inverse centered-argument formula are public. At `zeroAngle` with center `pi/2`, its actual value is `Complex.I*(r:Complex)`, agreeing with the existing marked imaginary normal coordinate. The paired `phaseWindowPair` is an actual open embedding into `Phase×Phase`, giving the product interface needed by the local boundary chart; the individual open embeddings can likewise be composed with further product maps.

This module constructs actual coordinates and continuous inverses. It does not assert a whole-loop transverse neighborhood, periodic disk-coordinate gluing, a solid-torus embedding, or any zero-framing comparison.

Lean 4.35.0-rc3 built the frozen source with 2074 jobs, no warnings and no errors. All 29 public declarations were queried for axioms and use only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or additional axiom occurs. SHA256: `67396955a33bf81c3b449b1b413c1c473f6de5292cdc5da2521efa0eef1c537b`. `build.json`, `build.log`, `AxiomAudit.lean`, `axioms.json`, and `axioms.log` record exact commands, the compatibility check, all queried declarations, and unchanged before/after hashes of this source, the compatible frozen local-boundary module, and the two reference circle files.
