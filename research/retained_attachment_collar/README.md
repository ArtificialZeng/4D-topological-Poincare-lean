# Actual retained collar after attachment

`RetainedAttachmentCollar.lean` composes the whole old outer product collar with the actual parent inclusion into the actual attachment. It proves a closed embedding and disjointness from the whole child piece. For the actual image of the old ambient open neighborhood it computes the complete quotient preimage, with empty child contribution. This proves openness in the entire new quotient, containment in the collar image, and coverage of the entire retained outer marking. An actual homeomorphism onto the collar range is exposed.

Frozen SHA-256: `5a2fa6268a4f6456e0e423246119cc51b7b915aa5a75b254ff88a0d08f3fac89`. Lean 4.35.0-rc3 build: 3465 jobs, zero warnings; all 11 public axiom queries use only the standard three axioms. Independent review: `research/retained-attachment-collar-semantic-audit.md`.

This is a real retained marking collar in the actual new attachment, not merely preservation of a closed marked set. It does not recognize the whole attachment as a four-manifold, give a parent inward collar at the new tube, or supply a framing comparison.
