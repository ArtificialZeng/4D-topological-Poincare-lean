# Independent finite normal coordinate review

Root read the entire two frozen sources, 403 lines, and independently checked
their use of the previously reviewed finite push-off. Separate fresh objects
were built for all four raw dependencies and both new sources. All 51 public
axiom queries passed on official Lean 4.35.0: zero source diagnostics or
warnings, only the standard three axioms, all 5,059 actual source dependency
hashes and 5,098 tracked records fixed. See `evidence/verification.json`.

The outside and per-kink local charts are actual maps into the finite quotient.
Their open embedding proofs use the actual off-trace quotient maps, with
port avoidance proved from strict radial inequalities. The local sigma index
is retained throughout; a chart at kink k does not silently use the whole
disjoint family as one coordinate chart.

The source hole chart is the actual center translation. Push-off and core
have whole-open-disk affine readouts and actual inverse-coordinate equations.
The displaced core source is identified explicitly. The ordered crossing
frame is the coprod of the two actual affine derivatives at those parameters;
its determinant is computed by the already checked single-kink local formula.

For zeros, nonzero boundary values give strict interiority and whole-hole
nonzero values give strict avoidance of every hole. Continuity then produces
a real positive source ball on which both graph and core lie in the outside
open chart. Whole-neighborhood coordinate and inverse formulas connect the
actual field push to its literal graph. Differentiability at a zero gives
the actual graph/core derivative frame and preserves the determinant of Df;
nondegeneracy gives bijectivity.

The n=0 case is allowed; no artificial kink is introduced. The boundary/hole
and regularity hypotheses are natural statements about the actual field,
not chart-existence or desired-sign assumptions. This batch computes the
chosen actual chart derivatives; it does not yet prove orientation
compatibility of a full finite atlas or global signed-sum invariance.
