# Original upper Whitney seam signs

The main theorem is `Poincare4D.H3.OriginalNativeLens.original_pasted_upper_seam_sign`. It keeps the chosen original pair, both corner charts, the ascending tube and the four-patch map `H`. The original curve must lie in the admitted ascending disk. The theorem uses the existing ascending disk admission and returns the shared strip and jet from the same collar.

## Actual local formulas

Let `s` be the outward time on either pure upper overlap. Let `W` be the derivative from the original corner to the actual ascending tube, with ascending coordinate listed first. The standard order of the old corner is descending then ascending, so `originalUpperTransition` includes the literal swap. Let `A` be the derivative of `χa.e ∘ N.ascSource.chart` and `L` the projected normal block of `W`.

- The original ascending source change is orientation preserving on the full admitted axis segment. Its derivative columns use the original curve and the actual reversal `!rev`. The proof extracts injectivity from the old ambient chart's derivative on the axis, so the continuation does not require a straight curve.
- The literal prescribed column at `(0,s)` is the derivative of the original nonlinear old corner in direction `(I,0)`. Its upper tube normal read is `L I`.
- The unscaled inward derivative of the upper strip is the old derivative in direction `(1,-1)`. The second term is in the original ascending tangent plane and its normal read vanishes. The same jet `ν` from the actual pasted strip is `λ • L 1`, where `λ = (seamScale rev t)⁻¹ > 0`.
- The actual transition satisfies `W(w,0) = (A w,0)` and `det W = det A * det L`. The map `L` is injective, and the signed upper coefficient is
  `Im(L I / ν t) = det W / (det A * (λ * Complex.normSq (L 1)))`.
  The denominator is positive, so the coefficient is nonzero and has the sign of `det W`.

The same ascending disk, the original radius witnesses and the four-patch supplier remain literal. This result supplies the normal component of the first column at each upper seam. The complementary horizontal coefficient in the full two-dimensional quotient is a separate calculation.

## Original orientation comparison

`original_upper_transition_chart_gauges` multiplies the actual corner and ascending tube chart gauges to give the sign of the exact `W`. The original corner gauge transports to its actual hit across the admitted real axis. The shared ascending tube gauge is constant along the original ascending edge interval. Both transport proofs use the locally constant actual chart gauge on a continuous path contained in its source.

`original_upper_pair_opposite_signs_of_endpoint_gauges` derives opposite upper signs on the two full pure overlaps from the recorded opposite B-system signs. It takes two explicit equations that calibrate the actual swapped-corner gauge at each recorded hit against its B-system sign with one common factor. The proof supplies the shared tube comparison. The original `IntersectionAmbient` orientation must still be related to the native upper chart gauges at the two hits. The existing `ActualCorner.oriented_determinant` computes the branch derivative in the admitted level chart using `OriginalHitAdmission`; the remaining comparison is between those admitted level chart gauges and a common orientation on the actual level, with the recorded B-system signs identified with the oriented-sheet signs. Global winding, the prescribed Whitney zero, the embedded disk and DET remain unproved in Lean.

## Files

| Module | Verified content |
|---|---|
| `H3ActualAscendingAxis` | Actual original second-axis differential and positive local source determinant |
| `H3UpperCornerColumn` | Literal old corner imaginary column on the admitted real square |
| `H3UpperStripJet` | Original upper inward read from an open germ with its exact coordinate direction |
| `H3OriginalUpperSeamSign` | Shared actual upper strip and signed determinant on both pure overlaps |
| `H3UpperChartGauge` | Exact transition gauges, transport and conditional original label comparison |
| `H3OriginalUpperSeamAudit` | Exact terminal type, real supplier ownership and owned dependency gate |

## Verification

All six official Lean 4.35.0 runs exited zero without warnings. The final audit checked 40 owned declarations and 63,772 declarations in their real kernel dependency closure. The only axioms were `Quot.sound`, `Classical.choice` and `propext`. It checked the exact type of the principal theorem, 20 declaration owners and the required upstream calls. Source binding verified 22 upstream source and receipt pins and six local source, object and log hashes. See [VERIFICATION.json](VERIFICATION.json) and the six `build/*-001.json` receipts. Maximum observed official elapsed time was 97.84 seconds and peak RSS was 4.99 GiB.
