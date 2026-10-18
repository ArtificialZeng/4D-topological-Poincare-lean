# Genuine two-sided collar gluing

Author fresh gate: **PASS**, official Lean 4.35.0. The full source has empty diagnostics; all 16 public declarations have only propext, Classical.choice and Quot.sound. 4631 actual import-header sources and 4667 tracked records were unchanged; freeze matches. Evidence: evidence/verification.json.

The map is genuinely pasted on the two closed signed half-intervals. It retains each original map on its entire half and the same pointwise zero marking. Full cross-side injectivity follows from the exact side preimage, forcing both times zero; it is not an injectivity premise about the glued map. Compactness produces the closed embedding. The entire open middle product image is proved equal to the union of both complete relative initial strips. Its relative preimages on the two ambient closed sides are exactly the original strips. The finite closed-cover complement argument then proves ambient openness. Signed-time iff conditions recognize the entire two sides.

This is a generic gluing theorem whose inputs are genuine one-sided collars. The actual dumbbell instantiation is a separate source under construction. It does not prove the original four-dimensional endpoint or ambient standardness by itself.

Independent review is in progress in ../two_sided_collar_glue_peer_review.
