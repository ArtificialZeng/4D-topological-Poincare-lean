# Independent standard complement: author verification

The final two-source author gate is **PASS**, recorded in `evidence_all/verification.json`.
Official Lean 4.35.0 rebuilt both complete sources with empty diagnostics. All 30 public
declarations (17 + 13, including abbreviations) use only `propext`, `Classical.choice`
and `Quot.sound`. The 5027 actual recursive import-header sources and all 5064 tracked
source/configuration/control hashes were unchanged. The final freeze is
`source-freeze-all.json`. Forbidden tokens and unresolved imports are both empty.
Independent review is recorded separately; this report is the author's account.

## Exact geometric statements

`StandardDottedComplement.carrier ε` is the explicit region

`{(z,w) : ℂ × ℂ | ‖z‖² + ‖w‖² ≤ 1 ∧ ε ≤ ‖z‖}`.

`mem_carrier_iff_ball` checks that the ball equation is genuinely Euclidean,
using the existing independent real-coordinate homeomorphism and its squared
norm identity. It is not the product sup-norm ball.

For ε > 0, the complete region has an explicit polar homeomorphism to
`Circle × radialBody ε`. The body consists of `(ρ,w)` with ε ≤ ρ and
ρ² + ‖w‖² ≤ 1. Both inverse identities and continuity on the entire closed
region are proved. Positivity excludes division by zero. This statement also
correctly handles empty regions when ε is too large.

The existing independent `StandardKirbyReference.tube` lifts, with its whole
original circle and closed complex disk parameters, into this region whenever
ε² + r² ≤ 1, ε > 0 and 0 < r < 1. It is a closed embedding, remains in the
literal original S³ equality face, and its polar coordinates are exactly the
original positive circle phase and `(height w,w)`. No desired tube position is
defined by transporting the actual parent tube.

For 0 < ε < 1, the actual radial body is homeomorphic to a closed Euclidean
three-ball. Its fixed linear real coordinates identify it with
`closedBall 0 1 ∩ {x : E3 | ε ≤ x 0}`. This cap is convex and compact, and the
explicit midpoint `((ε+1)/2,0,0)` has an open neighborhood contained in it.
Mathlib's proved gauge-rescaling theorem therefore supplies an ambient
homeomorphism sending the entire cap and its frontier to the standard ball
and sphere. Restricting that map constructs `radialBodyBall`; composing with
the polar chart gives the genuine `Space ε ≃ₜ Circle × closedBall 0 1`.

## Scope and continuation

These are independent model constructions. They do not identify the actual
plumbing parent with this model, preserve a Whitehead attaching torus, compute
the parent's Kirby zero framing, or recognize the original punctured
four-manifold as Euclidean. In particular the background S³ and the deleted
slice complement must remain distinct in later nullhomotopy statements.

The next comparison must keep the complete reference tube while constructing
a cut-ball model and matching its two whole feet. A mere abstract homeomorphism
to `S¹ × D³` would not identify the specified tube framing.

Reproduce the complete author gate with
`python3 research/standard_dotted_complement/verify_all.py` from the project root.
The earlier failed first-source check is retained under `failed-attempt-1/`;
its only repair was an explicit subtype annotation in the tube-injectivity proof.
The old one-source successful gate remains under `evidence/`. Neither is
substituted for the final two-source record.
