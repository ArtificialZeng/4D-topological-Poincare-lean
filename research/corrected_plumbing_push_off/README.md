# Corrected global push-off: exhaustive four-point intersection

`CorrectedPlumbingPushOff.lean` composes the explicit bounded normal section with the actual joint global plumbing push-off. It proves the full ordered source-pair intersection criterion, then identifies the entire image intersection as exactly four distinct points: the two original cross-sheet points and the two outside zeros of the normal section. The `Bool × Bool` parametrization is injective, and the intersection set has cardinality four.

The proof uses constancy on the whole hole disks to exclude collisions between the old crossings and new zero images. It does not infer distinct image points merely from distinct source parameters. The normal parameter may be any nonzero point of the closed complex normal disk.

Author gate **PASS**: four raw dependencies freshly compiled before this complete source, all empty diagnostics; all 13 public declarations queried, standard three axioms only; 4786 actual import-header sources and 4822 tracked hashes unchanged. See `evidence/verification.json` and `source-freeze.json`. Independent review is recorded separately in `../corrected_plumbing_push_off_peer_review`.

This source does not yet compute the four actual derivative signs, establish relative intersection invariance, or identify preferred framing. It is not the final Poincare theorem.
