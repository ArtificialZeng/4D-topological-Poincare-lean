# Global relative proper Morse construction

Author PASS: one complete source, two public theorems, three private helpers.
Official Lean 4.35.0 produced no source diagnostics. Compiled module census
matches the two public names; all axiom queries contain only the standard
three axioms. The source is frozen in `source-freeze.json`, and verification
is recorded in `evidence/verification.json`. Independent review is requested.

`exists_global_relative_proper_morse` works on finite-dimensional Hausdorff
sigma-compact smooth manifolds with corners. Given a smooth proper seed and a
closed set C whose interior contains the complete boundary, it assumes only
that the seed is Morse at the interior points of C. It constructs a globally
smooth proper function within distance one of the seed, Morse at every
interior point, and germ-equal to the seed at every point of C.

`exists_global_proper_morse_preserving_boundary` takes an open boundary
neighborhood N where the seed is already Morse at interior points. Normality
produces an open O containing the whole boundary with closure O contained in
N. Applying the first theorem gives an actual global function and an actual
open boundary neighborhood on which it exactly equals the seed. C is not an
additional input to this consumer.

The sequence is built by dependent natural-number recursion. At step n the
compact correction set is K(n+1) minus interior C, which contains only native
interior points. The support region is the complement of K(n) union C. The
state retains germ equality on all of C, so even points on its frontier keep
the seed's critical/Hessian predicates. The limit is locally a finite stage
on the entire ambient manifold, including boundary points. Uniform C0 control
proves properness. No boundaryless instance is imposed.

The stationarity and summable-bound proof adapts the independently accepted
`proper_global_morse/GlobalProperMorse.lean`. Its private germ-transfer
argument is adapted to a native interior point using the actual chart target
neighborhood, rather than assuming a boundaryless model. The imported compact
relative correction is the independently reviewed B9 result.

Immediate consumer: `proper_boundary_morse_seed` is constructing one actual
seed on the same capped W, with product formulas near both complete ends.
After its interior noncriticality near those ends is proved, this theorem
globalizes the interior while preserving both end Morse functions. Those
same-W inputs and their application are not claimed proved by this file.
Smoothing existence, handle calculus/product recognition and the original
Poincare theorem remain open.
