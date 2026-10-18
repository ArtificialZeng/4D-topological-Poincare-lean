# Independent review: actual regular push-off count and restricted invariance

**FINAL PASS. No mathematical or implementation defect was found within the exact stated scope.**

Reviewer: `supported_avoidance`, independent of `RegularPushOffCount` (root author) and `RegularPushOffInvariance` (cell author). Every definition and proof body in both frozen sources was read. No author proof, canonical source or frozen dependency was modified. The reviewer's own earlier `CorrectedNormalIndex` was only a frozen, freshly compiled dependency; it is not counted as an independently reviewed new source. Its independent review was performed by `cell_stretching` in `research/corrected_normal_index_peer_review`.

## Frozen source batch

| Source | Public declarations | SHA256 |
|---|---:|---|
| `RegularPushOffCount.lean` | 14 | `6d8c688e5b5c8044942cdfcbf4254430e6d5f12d458979d18315f8cf2c196e65` |
| `RegularPushOffInvariance.lean` | 4 | `0129fc52649a31189f747b8a4a84867d5db59e08c69f818b896475a192cd0df1` |

Both source paths are in `research/regular_push_off_count`. The exact hashes match its final two-source manifest and final author PASS. The separately recorded semantic-read hashes also match.

## Geometric counting and no repeated intersections

The parameter type is the sum of the **actual** closed-disk zero-set subtype and `Bool`. Its map sends a zero to its actual core image, and each Boolean to the corresponding actual displaced crossing image. `point_injective` checks all four combinations: zero/zero uses the full actual-core fiber theorem and hole nonvanishing; zero/crossing uses the proved actual image disjointness in either direction; crossing/crossing uses the distinct actual crossing images for nonzero normal parameter.

`range_point` is exactly the actual image intersection `range(push ...) ∩ range(core ...)`, using the complete actual section-pair classification. Thus it does not drop an exceptional quotient seam case or substitute an abstract point family for the actual intersection set.

`pointSign` obtains a frame by `Function.invFun`. Its behavior off the actual point range is irrelevant: the sum is only over that range, and `pointSign_point` proves that injectivity recovers the unique correct parameter there. The equivalence of the parameter type with the actual range therefore changes indices without multiplying a geometric point's contribution. `signedCount_eq_actual_intersection_sum` further rewrites the sum directly over the actual image-intersection subtype.

## Actual ordered derivative frames

For a zero, the assigned frame is `graphFrame (fderiv ℝ f z)`. It is proved equal to the literal coprod of the derivative of `(z, f z)` **first** and the original horizontal-core derivative **second**, when `f` is differentiable at that zero. The independently reviewed `GeneralZeroGerms` supplies the actual whole source-neighborhood expressions and true chart inverse readouts, not only a value or formal derivative at the zero. Under the final boundary-nonzero and hole-constant assumptions, it also derives that each zero is a strict source-interior point away from both closed holes, so the genuine outside chart applies.

At a crossing, the frame is the existing actual affine-sheet/opposite-core derivative frame, with the displaced opposite-sheet parameter retained. `push_hole_sourceChart` proves that the general normal-section push-off has that same affine expression on the whole actual open hole chart, since the field is literally constant on the full closed hole. These facts establish the actual-map interpretation of the frame in the regular admissible class. Nonzero normal derivative determinant gives bijectivity of every zero frame; each affine crossing frame is already proved bijective.

The counting identities are algebraic extensions and can be stated with weaker assumptions than this full geometric interpretation. In particular, the bare count-to-normal-sum identity itself does not assert that a boundary zero has an interior chart or that a nondifferentiable field has a geometric derivative. The final invariance theorems explicitly supply boundary nonvanishing, differentiability at all zeros and nonzero derivative determinants; no missing geometric hypothesis is silently supplied by the counting definition.

## Finite sums and actual index bridge

The image-range sum is reindexed by the proved bijection. When it is split into zero and crossing components, the proof explicitly installs a `Fintype` using `hfinite : (zeroSet f).Finite`; the Boolean component is finite as well. Thus the decomposition does not use an infinite `finsum` junk value as if it distributed over the two components.

The zero contribution is the genuine sum of integer-valued signs of the actual normal derivative determinants. `NormalFrameIndex.graphFrame_sign` follows from the actual graph/core block determinant computation, not a sign assigned to force a target result. The two affine crossing signs give the other contribution. The resulting identity is

```
signedCount negative f w
  = ComplexNormalIndex.normalIndex 3 f + (if negative then -2 else 2).
```

The two zero-set definitions used here are definitionally the same actual set of zeros in the radius-3 closed disk. The general normal index is a finite sum of real derivative signs, not a constant chosen by definition.

## Exact invariance and zero-result hypotheses

The fixed-boundary and boundary-homotopy results retain the following endpoint assumptions for both actual fields: continuity on the source closed disk, the actual normal-radius bound, literal values equal to the same nonzero normal parameter on each full closed hole, finite zero sets, nonzero outer boundary values, differentiability at every zero and nonzero derivative determinant there.

The fixed-boundary theorem uses `EqOn` on the **entire** actual radius-3 sphere. The boundary-homotopy theorem instead uses an actual continuous map on `I × sphere(0,3)` that is everywhere nonzero, with both endpoint formulas proved. It does not assume or conclude an ambient homotopy of immersed disks, and it does not require unproved regularity or finiteness throughout an interior homotopy. The established general normal-index theorem applies to these exact endpoint and boundary data; adding the same two actual crossing contributions gives equality of the actual counts.

For the final zero theorem, `f` is in the same natural finite regular normal-field class and agrees on the entire outer sphere with the **actual** constructed cutoff normal field. Boundary nonvanishing of `f` is derived from that equality and the actual reference field's proved boundary nonvanishing. The reference field's continuity, finite actual zero set and regular actual derivatives are supplied by proved lemmas. Its actual index is `+2` for the negative plumbing sign and `-2` otherwise, for every nonzero complex normal parameter, not merely a positive real one. That computed value cancels the actual two crossing signs. No desired zero count, desired framing, normal-index value or geometric local-chart conclusion is an input hypothesis or structure field.

## Independent fresh gate

The peer gate adapted the author checker to this unique directory, added the frozen raw dependency manifests/checkers to the tracked inputs, and checked exact per-file public counts. Official Lean 4.35.0 was used, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.

It freshly compiled, in order, `ComplexNormalCoordinates`, `ComplexNormalIndex`, `NormalFrameIndex`, `GeneralNormalSection`, `GeneralZeroGerms`, `CorrectedNormalIndex`, and then the two reviewed sources. All research objects were produced in this peer directory's `objects`. Only that fresh object path followed by the canonical official environment was used; no author research object was loaded.

All eight full-source runs returned exit 0 with empty diagnostics. All **18** named public declarations (14 + 4) were queried using whitespace/attribute-tolerant parsing. Their only axioms are `propext`, `Classical.choice` and `Quot.sound`. There are no forbidden proof tokens or unresolved imports. All **5296** actual recursively parsed header-source hashes and **45** additional configuration/manifest/checker hashes were unchanged, for **5341** tracked hashes in total. Both reviewed source hashes and all six frozen raw dependency hashes match the author manifest.

Reproduce from the workspace root:

```sh
python3 research/regular_push_off_count_peer_review/verify.py
```

The canonical peer result is `evidence/verification.json`. Complete source logs, axiom output, declaration list, commands, environment and before/after hash records are in `evidence/`; `semantic-read-hashes.json` records the exact read sources.

## Scope and remaining limits

This proves a real finite geometric-point count and its relative invariance **within the stated bounded, closed-hole-constant normal-graph class**, under equality or nonzero homotopy of the outer normal boundary values. It also proves zero count for that class with the exact constructed corrected boundary values. It does not prove invariance for arbitrary ambient perturbations, arbitrary immersed disks or changes of peripheral trivialization. It does not identify a preferred longitude, prove a required zero framing, establish Casson-handle standardness, or close the full four-dimensional Poincare formalization.
