# Independent review: general actual normal-section push-off

**FINAL PASS. No defect was found in the stated mathematical or implementation scope.**

Reviewer: `supported_avoidance`, independent of both new proof sources authored by `geometry_replacement`. Every proof body was read, including the source/image classification, neighborhood construction, inverse formulas and determinant transport. No author source, canonical source or frozen dependency was edited.

## Frozen sources

| Source | Public declarations | SHA256 |
|---|---:|---|
| `GeneralNormalSection.lean` | 21 | `086baef165ae8c09b93b6131f229c6f9a7ef7f987ddbfa6baccc4628a87619df` |
| `GeneralZeroGerms.lean` | 19 | `0cd5d47557effa71b1eb33cb564f43585339bb85001355fe45ab2badcac5ff59` |

The actual reviewed paths are in `research/regular_normal_push_off`. These hashes match the final author manifest and author PASS. Its frozen manifest is copied into `evidence/freeze-input.json`.

## Mathematical checks

`boundedSection` is the literal field restricted to the actual source closed disk, with codomain membership proved from the supplied normal-radius bound. Its continuity is obtained from `ContinuousOn` on that disk. `push` is the existing actual variable-section plumbing map applied to this section; it is not a newly assumed map with desired intersection properties.

The hole hypothesis states actual field values on the closed geometric holes. It gives the exact section values there and at the two source centers. For nonzero `w`, an actual zero cannot be one of those centers. The proof of `zeroImage_injective` uses the full actual `core_eq_iff` and rules out both exceptional center identifications; it does not assume the original core is injective globally.

The complete source-pair classification `push_eq_core_iff` is transported from the existing actual variable-section theorem, retaining the displaced opposite-sheet source. Its image consequence is exactly the union of all actual zero images and the two existing crossing images. The zero images are proved disjoint from those crossings, and the crossings are distinct for nonzero `w`. The finite and `ncard = zeros.ncard + 2` conclusions use the actual injection and disjoint union; finiteness of the field zero set is explicitly required only where used. No unproved finite-zero or intersection-cardinality assertion is a structure field.

Positions are genuinely derived. A zero in the closed source disk has strict norm below 3 because of the boundary nonvanishing hypothesis. It lies strictly outside each closed hole because the field there equals the fixed nonzero parameter. Thus its graph point lies in the genuine existing outside-chart source. `ContinuousOn` at this interior point supplies continuity at that point, and openness of `outsideSource` produces a full positive-radius source ball on which both the actual graph and the original horizontal core remain in that same chart.

`sourceChart` is the actual subtype restriction of the identity on the plane, and `isOpenEmbedding_sourceChart` proves its open embedding into the closed disk. The whole-ball `push_outsideChart` and `core_outsideChart` formulas follow from the real outer-piece quotient formulas. The actual open-embedding range homeomorphism is then used to prove both exact inverse readouts. `exists_zero_outside_germs` supplies this entire neighborhood from the natural field assumptions, rather than taking a desired coordinate neighborhood as input.

The ordered derivative frame is literally assembled from the derivative of `(z, f z)` first and the derivative of the original horizontal core second. Differentiability of `f` at the point yields the graph derivative; the actual block-frame determinant calculation gives `det(outsideDerivativeFrame f z) = det(fderiv ℝ f z)`. Nonzero normal derivative determinant then gives bijectivity. This is a local coordinate calculation, with differentiability and nondegeneracy stated exactly where needed.

Finally, the map on each entire closed hole equals the actual constant-normal push-off. The actual open source-hole chart therefore has the existing full affine-sheet formula, for either plumbing sign and either branch. This is a whole-neighborhood equality, not merely a point or formal derivative assertion.

The local `zeroSet f` is definitionally the same set as `ComplexNormalIndex.zeroSet 3 f`: actual zeros in the radius-3 closed disk. No general-index invariance theorem is assumed or proved here.

## Independent fresh gate

The peer script `verify.py` was adapted into this unique directory, with all installed package configurations locked in addition to the actual recursively parsed import-header source closure. It uses official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.

Both complete proof files were freshly compiled into this peer directory's `evidence/objects`. The only research object path used in `LEAN_PATH` was that fresh peer path, followed by the canonical official environment. No author object was used. There are no raw research dependencies beyond the two reviewed files; the second imports the first freshly produced object.

Both whole-source runs returned exit 0 with empty diagnostics. All **40** named public declarations were queried, with whitespace/attribute-tolerant parsing and exact per-file count checks. Only `propext`, `Classical.choice` and `Quot.sound` occur in their axiom output. No forbidden proof tokens or unresolved imports were found. The **4072** actual recursive header-source hashes and **37** additional configuration/manifest/checker hashes were identical before and after, for **4109** tracked hashes in total. Both source hashes and the manifest remain equal to the final freeze.

Reproduce from the workspace root:

```sh
python3 research/regular_normal_push_off_peer_review/verify.py
```

The canonical gate result is `evidence/verification.json`. Full source logs, axiom log, declaration list, commands, environment, frozen input and separate before/after source/configuration hashes are stored there.

## Scope

This establishes actual bounded-section maps, exhaustive geometric intersections, cardinality under finite zeros, genuine local chart germs and ordered derivative frames. It neither imposes nor concludes a globally differentiable field, a global smooth or oriented manifold structure, a signed intersection invariant, a preferred boundary longitude, zero framing, or Casson-handle standardness. General normal-index sums and invariance are separate modules. No target conclusion is supplied as a hypothesis or structure field.
