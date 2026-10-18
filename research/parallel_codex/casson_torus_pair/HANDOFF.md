# Actual one-kink corrected torus: complete sphere normalization

The five proof bodies listed in `source-freeze.json` are frozen. Each has compiled as a complete source with official Lean 4.35.0 and an empty diagnostic log. The terminal source is `ActualTorusStandardization.lean` (SHA `b082036b80495a394695c851553b72c6c89424bd883205f32d24f44eba9cb092`). The fresh author integration has FINAL PASS in `evidence/verification.json`: nine fresh complete sources, all 41 compiled-public axiom queries standard, zero diagnostics and all 57,754 hashes unchanged. The freeze file's pending wording is historical, not the final gate result.

The terminal is `Poincare4D.CassonTorusPair.exists_actual_torus_standardization sign hr hr1`. Its only geometric input is `sign : Fin 1 → Bool`; `0 < r < 1` specifies the target radius. It constructs an actual homeomorphism of the same three-sphere. For EVERY original outer-torus parameter `p`, it sends `CassonTorusProfile.actualCorrectedPoint sign p` to

```
StandardKirbyReference.sphereHomeomorph
  (StandardKirbyReference.tube r hr hr1
    (FiniteOuterCoordinates.circleCoordinate 1 p.1,
      CassonTorusPair.standardNormal hr p.2))
```

`standardNormal hr w` has literal underlying value `(r / normalRadius) • w`. The original point is literally `finiteOuter sign (outerCoordinates (markingTwist sign p))`. Thus the assertion covers the ENTIRE original corrected solid torus, including its normal rim and every longitude. It is neither merely a center-circle comparison nor an existential choice of an unmarked ball.

The constructed map first shrinks the original physical torus with the already proved same-sphere ambient shrinking homeomorphism. The frozen actual profile producer reads the shrunken torus with the original longitude and a longitude-independent embedded planar normal profile. A compactly supported planar center move, an actual planar homeomorphism-germ linearization, and a single global normal reflection straighten a genuine small whole normal disk. An actual compactly supported normal radial homeomorphism then expands it to the requested radius. All planar changes are lifted through the actual sphere product chart, with their complete closed-tube parameter formulas.

Dependencies: the three complete minimal compatibility copies are included in the fresh author gate and all their compiled public declarations are queried. The profile source is freshly rebuilt as a dependency. Forty-six newly built pinned reference modules have successful complete-source records in `reference-build/runs.json`; those objects are explicit cache reuse in the final gate, not previously independently reviewed objects. Original reference and canonical files were not changed. `reference-build` also retains unsuccessful development attempts; use the final successful record for each module and the actual selected hashes, rather than claiming that every historical attempt succeeded.

The parent is consuming this exact formula in `casson_finite_standard_pair/FinitePairFromSphere.lean` and `ActualFiniteStandardPair.lean`, targeting the genuine filled one-kink pair and a marked bidisk. Those downstream sources are not part of this batch. No claim about arbitrary finite-kink cancellation, the original weak chosen-tube framing, the infinite Casson pair, or the full four-dimensional theorem follows merely from this batch.
