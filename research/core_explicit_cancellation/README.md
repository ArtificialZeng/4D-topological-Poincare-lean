# Actual single-kink comparison and unresolved relative outer marking

The actual full parent comparison is proved, not assumed. `CoreExplicitCancellation.parentHomeomorph` maps `GlobalSelfPlumbing.Space negative` homeomorphically to the independent `StandardDottedComplement.Space ε`, under only the positive numerical radius/margin assumptions. `parentHomeomorph_periodicTube` retains the entire actual explicit solid torus, with angle `θ - 3/4` and the identical complex normal parameter, including the closed-disk boundary. Root's `SingleKinkCancellation.lean` consumes these results to construct the actual filled parent homeomorphic to a Euclidean four-ball.

Source roles and actual checks:

- `research/standard_cut_triangular_coordinates/StandardCutTriangularCoordinates.lean`: 16 public declarations. The prior uncompiled candidate was transferred from supported_avoidance; only the three identified Bool/subtype elaboration issues were repaired. Entire official Lean 4.35 source exits 0 with an empty final log.
- `CoreCutNormalization.lean`: 14 public declarations. Resumes the earlier own `StandardSliceNormalization` draft under a new independent module name; genuine whole cut-space/face/feet/tube normalization. Entire official source exits 0, empty log.
- `CoreExplicitCancellation.lean`: 10 public declarations. Proved quotient descent and actual full-parent/full-tube terminal; official entire source exits 0, empty log.
- `OuterCutBands.lean`: 16 public declarations. Genuine original outer-band positions in the same explicit cut crossing/four-ball: normalized translated axis coordinates, exact original normal disk, both full height ±3 endpoint disks, and complete same-foot intersection criterion. Entire official source exits 0, empty log.

All 56 public declarations were actually queried in `AxiomAudit.lean`; official Lean exits 0 and `axioms.log` contains only `propext`, `Classical.choice`, and `Quot.sound`. `source-freeze-all.json` records the exact proof hashes. This is **not** a full fresh recursive dependency/config-hash gate or an independent review. The numerical direct checks are kept separate from canonical validation. The raw geometric dependencies are the frozen two-source `triangular_body_ball` batch and `slice_fold_comparison`; canonical and other authors' frozen sources were not edited. No sparse canonical overlay was created.

The original historical `standard_slice_normalization` draft was preserved. Its imports were adapted only in the new `CoreCutNormalization` source. `pre-resume-sha256.txt` preserves the prior draft/triangle hashes.

## Remaining actual relative cancellation problem

No theorem here says that the original outer torus, after the derived ±2 normal twist, becomes an unknotted solid torus under the constructed cancellation. The full dumbbell straightening controls the two feet and generator tube, and does not prescribe the remaining two outer bands. `OuterCutBands` removes the unknown-homeomorphism notation before straightening, but its explicit band positions alone are not a proof of the final marked pair.

A proposed route through the central `T² × I` coordinates encounters a genuine full-gluing obligation: the integer phase shear which longitudinalizes the generator tube changes the meridian slope on an axis solid-torus face. It cannot be extended over both faces just by declaring it an ambient map. One must carry the actual material clasp and its framing through cancellation. An alternative is an explicitly embedded compressed Seifert disk, using the added two-handle to compress the actual punctured-torus surface, followed by a full normal-disk comparison. Neither construction has been completed here. No desired outer-mark identity, unknot certificate, or framing condition was added as an input.
