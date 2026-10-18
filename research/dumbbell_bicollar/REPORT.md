# Actual whole dumbbell bicollar: checkpoint

**Author fresh PASS; independent review pending; not integrated.**

The whole frozen source has been compiled with official Lean 4.35.0 and empty diagnostics. All 24 public declarations have only `propext`, `Classical.choice`, and `Quot.sound`. All 5777 actual import-header source hashes and 5813 tracked records stayed unchanged; forbidden and unresolved checks are empty. See `evidence/verification.json` and `source-freeze.json` (SHA256 `8340dfd99c3d7f396e456daa27295d792ad30e2f3b4abc0c75527fb751d448ca`).

The actual inner radial collar is reparameterized by t/2. Its zero section remains the original sphereBoundary. The actual independently verified exterior collar uses those same original S2 parameters and has positive times strictly outside the entire original ball. The already verified generic closed-cover glue produces the whole closed bicollar with no additional collar, local-flatness, embedding, or neighborhood hypothesis. The source proves its closed embedding, exact zero marking, signed-time membership in the entire ball/interior/frontier, and openness of the entire middle product image in the original S3.

The terminal `exists_marked_bicollar` is a concrete theorem about the original dumbbell parameterization. It is not yet accepted into the canonical project because independent review has not been run. No ambient standardness, complementary ball, preferred framing, or original four-dimensional Poincare theorem is claimed.

Next action: independent complete source and fresh public-axiom review, then import-only promotion and full canonical verification. Keep the author's frozen source unchanged; repairs, if required by review, need a new freeze and fresh gates.
