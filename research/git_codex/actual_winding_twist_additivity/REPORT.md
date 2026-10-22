# Actual winding multiplication and original boundary-coordinate twist

The existing `Poincare4D.ActualIntegerFramingObstruction.integerWinding` is retained unchanged. This packet proves its genuine multiplication additivity for arbitrary nonzero continuous complex loops, the effect of multiplication by u^n for every integer n, and an actual quotient-boundary coordinate-twist consumer for an independently prescribed section. It does not construct a geometric boundary twist of a Whitney disk.

## Actual raw targets and proofs

`windingProductTarget` is frozen in WindingTwistTarget-001 before either Core. `loopProduct` is the literal pointwise complex multiplication of the original continuous maps Circle→(ℂ\{0}). For every c₁,c₂:

    integerWinding (loopProduct c₁ c₂) = integerWinding c₁ + integerWinding c₂

For every original c and every integer n, including negative n:

    integerWinding (loopProduct c (standardTwist n)) = integerWinding c + n

The actual public theorem is `Poincare4D.ActualWindingTwistAdditivity.integerWinding_loopProduct`. It takes the SUM of the ACTUAL existing realArgument lifts. Complex exponential additivity and the proved normalization identity show this sum lifts the phase of the ORIGINAL product loop. The existing `realArgument_independent` identifies its endpoint displacement with the product's existing chosen-lift invariant. The original 2π endpoint formulas then give the integer sum. No initial argument is silently set to zero; arbitrary chosen-lift constants are covered by the supplier's genuine lift-independence theorem. This is not a new winding definition, a logical nullity test, or merely evaluation of standard loops.

`integerWinding_coordinate_twist` consumes that theorem and the existing `integerWinding_standardTwist`. `standardTwist_value` identifies the literal output value with (u:ℂ)^n.

## Actual original quotient-boundary section consumer

`actualBoundaryCoordinateTwistTarget_holds` has only the original native halfspace-four X, smooth d, compact source S, actual E:S≃ₜClosedDisk, rank/interior on S, independently prescribed actual boundary section sigma, and integer n as raw inputs. It internally invokes the existing `producedFramingData`, obtaining D and the SAME actual globally real-linear quotient coordinates. It never assumes a desired trivialization, coordinate loop, winding value, section extension, or zero obstruction as extra raw data.

`twistedBoundaryValue D n u` is exactly the inverse of D.diskCoordinates.linearEquivAt applied to `(D.loop u).val*(u:ℂ)^n`, at the SAME literal source boundaryBase E u. `twistedBoundarySection` proves true native TOTAL-quotient-space continuity through the SAME trivialization inverse and nonzero values through its real-linear fibre equivalence. `twistedBoundaryValue_coordinates` verifies the exact complex-coordinate identity. This is a genuine new section, not an arbitrary assumed successful coordinate prescription.

The original D.coordinate_restrict also identifies these disk coordinates with the actual global smooth trivialization on D.coordinates.room; the source, d and quotient are not changed. Signed winding is measured in the SAME D coordinates throughout; equality of signed obstruction across arbitrary orientation-reversing re-trivializations is not claimed.

The exact consumer proves:

    HasNonzeroExtension (twistedBoundarySection D n)
      ↔ integerWinding D.loop + n = 0

It uses the original boundary-extension theorem with exact sigmaN values, identifies its coordinate loop with the literal product, and applies the already established nullity↔integer-zero theorem. `WindingTwistConsumer` fully expands BOTH frozen raw targets and consumes the actual producers; it does not merely use an abbreviated alias as a consumer.

## Mathematical role and honest limitations

This is the missing additive invariant layer for the later geometric boundary-twist/framing-obstruction argument (Freedman 1982, *The topology of four-dimensional manifolds*, printed p.437, the obstruction/boundary-twisting passage referenced by the dispatch). The actual proof here rests on the existing real covering lifts and their proved uniqueness; no additional classical geometric theorem is made an axiom.

Multiplying a section's coordinates changes sigma. This packet does NOT prove that the changed sigma still satisfies the originally prescribed Whitney sheet/corner data, that an actual geometric boundary twist realizes it on the disk, or that the original canonical Whitney sigma has zero obstruction. The source framing sign/coherence construction, actual geometric move, relative twist control, DET, Whitney move, 2/3 cancellation and original Poincaré remain outside this packet. No coordinate trick is used to declare those goals solved.

Reciprocal/conjugation and concatenation variants were optional and are not included. Negative integer coordinate twists are already included in the actual statement. No actual disk is modified here.

## Verification

Official Lean 4.35.0 builds use the inherited verified object bank read-only and the captured local wrapper with a 240-second/5-GiB per-process watchdog. The target froze before the proof; all current source and object hashes, exact raw consumer bodies, accepted receipts, all-owned declaration census (public/private/generated), and source-pinned suppliers are recorded in VERIFICATION.json and SOURCE_PINS.json. All failed attempts and their exact compiler logs/source snapshots are preserved; failed elaborations are not accepted proofs. The frozen target has three harmless unused-binder style warnings; successful proof/consumer/final gate logs are recorded separately rather than misreported.

No Git, model invocation, foreign source edit, dependency rebuild, broad imported-library declaration census or whole-bank rehash was performed. The actual generic invariant producer and boundary consumer are complete in the frozen declared scope.
