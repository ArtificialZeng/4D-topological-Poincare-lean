# Independent review: actual coordinate-frame transport

**FINAL PASS.** Full frozen source and its actual transition dependency were read; no author source was edited. Reviewed source SHA-256: `8431b95a2dd4b3f4e71ce09215e60b5a62a900e287a58ad40b8e5ea6413a203e`.

`derivativeFrame` is the literal ordered coproduct of the two real derivatives, with the pushed-off/source map first and the old-core/source map second. The chain rule correctly postcomposes each derivative by the target transition's real-linear part. The affine offset disappears from the derivative; linearity distributes this target postcomposition over the coproduct. The resulting four-dimensional determinant is multiplied by the actual transition determinant, which the imported full physical overlap proof establishes to be exactly `1`.

`frameSign` retains the degenerate value `0`, and the sign-transport statement follows from equality of the actual determinants. No nondegeneracy or preferred orientation is silently added to these generic algebraic statements.

`actual_overlap_frames` uses the actual chart-map equality to recover the second-chart intersection coordinate, in the correct direction, for both transformed maps. Its frame conclusion concerns exactly the literal affine composites `transition ∘ f` and `transition ∘ g`. It does not identify arbitrary separately supplied second-chart germs merely because their intersection values agree; a consumer using a different coordinate germ must still establish its actual germ/composition equality. Nor does this module permit changing either immersed disk or its boundary data. It is a chart-transition calculation, not a relative-intersection invariance theorem or preferred-longitude result.

Independent official Lean 4.35.0 gate: the raw `PlumbingOrientationTransitions` dependency and the whole reviewed source were freshly compiled, in order, into this review's own objects with empty diagnostics. All 7 public declarations passed axiom queries, with only `propext`, `Classical.choice`, and `Quot.sound`. All 4953 actual import-header sources and 4992 tracked source/configuration/provenance hashes remained unchanged; freeze matches, forbidden tokens and unresolved imports are clean.

Machine evidence is in `evidence/verification.json`, with complete query source/logs, fresh-object hashes and before/after source manifests.
