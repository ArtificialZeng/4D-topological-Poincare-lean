# Independent native winding transport review

Reviewer root read the entire frozen source. The proof uses an actual real lift
of the given loop through the positive-period covering, adds a real
representative of the translation, and applies Mathlib's endpoint-difference
formula to both lifts. The constant cancels. No degree identification or
abstract cyclic-isomorphism orientation is an assumption.

Subtraction uses that same translation result. Centering changes the actual
path pointwise by subtracting its old basepoint; endpoint casts only use equal
points and are handled explicitly. The continuous-circle-map consumer proves
the equality of entire mapped paths and preserves the native winding even
when the original target basepoint is arbitrary.

Independent official Lean 4.35.0 fresh compilation and all 15 public axiom
queries passed, with zero source diagnostics and warnings, standard three
axioms only, unchanged 3,369 source dependency hashes and all checker/config
hashes. See `evidence/verification.json`. No author object for the reviewed
source was used. Arbitrary sphere degree and geometric framing are separate
consumers, not conclusions claimed by this transport lemma.
