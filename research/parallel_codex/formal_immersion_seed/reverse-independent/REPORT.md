# Independent review: FormalImmersionReverse

FINAL PASS, 2026-10-18. Reviewer did not author this target source. No author proof, canonical source, or pre-existing object was changed.

## Mathematical scope

The full source was read, together with the actual `BundleMapRepresentative`, `GermEquiv`, and subtype pullback contracts and the already accepted forward `toPullbackGermEquiv` construction.

* `pullbackProjectionRepresentative` is defined on the entire literal pullback. Its second-coordinate projection is continuous, carries the actual section to the target section, and covers the given continuous base map. Fibrewise injectivity uses equality of the first coordinates on a fixed pullback fibre, then equality of second coordinates. It never requires the base map to be injective.
* `GermEquiv.fromPullbackRepresentative` retains exactly `e.chart.source` and the total formula `(e.chart z).val.2`. Openness and all-section coverage come from the given actual germ equivalence. The projection equation combines the pullback subtype equation with the identity-base germ equation. For fibre injectivity the latter identifies both first coordinates with the same source base point, so equality of projected values gives equality in the pullback; the actual chart's injectivity finishes the proof.
* Both source and pointwise formula simp theorems are definitional equalities, without shrinking or changing representatives.
* `nonempty_bundleMap_iff_pullbackGermEquiv` combines this genuine reverse construction with the accepted finite-dimensional Euclidean forward bridge. The reverse constructions only need a topological fibre with zero. The forward direction, and hence the displayed iff, uses finite-dimensional real normed fibres through the previously proved local-equivalence theorem. No Hausdorff, base-map injectivity, global product chart, or base immersion is assumed or concluded.

No mathematical or interface blocker was found. This closes equivalence of the two exact formal inputs; it does **not** realize an immersion of the base or close the open-immersion theorem.

## Independent kernel evidence

Official Lean 4.35.0, fresh empty `reverse-independent/objects`, session 9738 completed with exit 0. Whole source: zero diagnostic bytes. Native defining-module enumeration and `collectAxioms` checked every compiled target declaration: **17 total / 5 public**, all axiom dependencies contained in `propext`, `Classical.choice`, `Quot.sound` (one generated proof is axiom-free). Enumeration output is a deliberate census, not compiler diagnostics.

The target selected by the loader is this independently generated object. The author's reverse objects and development objects are absent from `LEAN_PATH`; the runner rejects any target fallback among its reused base paths. **6205 actual loaded modules** are recorded in `actual-loader.json`. Previously accepted canonical/reference/toolchain objects were reused read-only; this review does not claim a fresh rebuild or fresh independent audit of their entire closure. Six explicitly scoped source/freeze/direct-dependency/tool/runner hashes were unchanged across the actual run, as recorded in `hashes-before.json` and `hashes-after.json`.

Final target source SHA256: `467437c5cae65da17d8c21b801772fd2bbc4f514def092e1fe6edbf7cd60367e`, matching the author's freeze.

Evidence: `verification.json`, `runs.json`, `whole-source.log`, `all-declarations.log`, `compiled-declarations.json`, `actual-loader.json`, and `environment.json` in this directory. No source repair is requested.
