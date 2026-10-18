# Independent review: finite physical interior orientation transitions

Result: **PASS**, 2026-10-17 (Asia/Shanghai). No mathematical defect or requested repair was found. The reviewer did not edit the author sources, frozen dependencies, canonical sources, or configurations.

## Reviewed batch and provenance

The complete bodies of these four `cell_stretching` sources were read and independently rebuilt:

| Source | Public queries | Frozen SHA-256 |
| --- | ---: | --- |
| `FiniteSeamCharts.lean` | 15 | `733666aa1a12a1221ef8a8bb8f435cf86feb1716010cb27e664fba5a66fd6259` |
| `FiniteOrientationTransitions.lean` | 20 | `2892ccbe643aced8ad01dc0b3f4a2fdf1673815c85eee04b08c5110a50fb8aef` |
| `FinitePhysicalInteriorCover.lean` | 10 | `9f8ad68deb21a2f9a704a6fcd907e0abc223df3b10a159fbde6cbb42953107dd` |
| `FiniteFrameTransport.lean` | 5 | `2ca03d54f18e8b5d5319d5772b38781e61d63df1fe8d7481c4423f113613b242` |

The 50 queries cover all 47 explicitly named source declarations, including the `ChartIndex` inductive type, plus its three constructors. The parser accepts leading whitespace and same-line attributes. Generated recursors are not presented as new proved theorems.

Five previously reviewed finite-geometry sources were freshly recompiled as dependencies: `FiniteNormalPushOff`, `FinitePushOffFibers`, `FiniteVariablePushOff`, `GeneralFiniteNormalSection`, and `FiniteNormalCharts`. They are not counted as new independent review objects. `FiniteZeroGerms` is not imported. Every source was compiled into this peer review's own `objects/`; no author objects were used. The raw source hashes are recorded in the final author manifest and checked independently.

## Semantic checks

### Entire seam source and actual quotient topology

The new seam map uses the entire original open annulus times the strict normal disk, including the actual seam level `‖z‖ = portRadius`. It is not restricted to a centre line or to the strict local/outside pieces. On its low side the whole actual local patch lies in the previously established common model. On the high side `highOutside_mem_corridor` proves the actual translated base satisfies the common corridor bounds, using the explicit annulus radius, both port-centre signs, and real/imaginary norm estimates. Thus `seam_mem_common` supplies a genuine range witness for every source point.

`seamLift` uses the inverse of the actual open-embedding range homeomorphism; its open embedding follows from the literal composite with the original one-kink seam chart. Composing with the actual common-model map proves `finiteSeamMap` is an open embedding into the existing finite plumbing quotient topology. Low and high branch equalities, exact high-side physical coordinates, and full port-face parameters are all proved. No desired openness or orientation conclusion is passed in as a field.

### All nine overlap families

`chartMap_overlap_transition` exhausts all ordered index-family pairs:

| Source family | Target family | Proved actual overlap behavior |
| --- | --- | --- |
| local | local | Equality of the actual disjoint-sum local inclusions forces the same kink label; injectivity gives identical coordinates. |
| local | outside | Impossible by the full quotient collision criterion and strict local trace avoidance. |
| local | seam | Actual common-model collision recovers the kink label and the signed-swap/identity coordinate formula; involutivity supplies the displayed direction. |
| outside | local | Impossible by strict outside trace avoidance. |
| outside | outside | Actual outside-chart injectivity gives identical coordinates. |
| outside | seam | The low case is excluded by the actual quotient collision criterion; the high case gives translation by the negative actual finite port centre. |
| seam | local | The reverse actual local/seam equality gives the signed-swap/identity formula with the recovered kink label. |
| seam | outside | The reverse actual outside/seam equality gives translation by the positive actual finite port centre. |
| seam | seam | Injectivity through the actual common map and its old-map coordinates recovers the complete finite label; original seam-label separation and seam-chart injectivity then give identical coordinates. |

The statement is on every actual coordinate collision, not selected overlap centres. Different labels and disjoint chart families are handled by proved impossibility, not by assuming the desired coordinate equality. The derivative is the actual global affine representative of this complete overlap formula. Its linear part is the identity or the actual signed swap, whose real determinant is proved `+1` for either sign; translations contribute no derivative. All candidate indices are allowed, but only actual nonempty overlaps have geometric content.

### Full literal interior cover

Each local, outside, and seam image is separately proved disjoint from the entire literal finite boundary set. In particular the seam proof checks both representatives, including the signed right local port and the translated outside base bound.

Conversely `exists_chartMap` performs induction on every actual quotient representative. A local-good point is in the strict physical cross or on an actual port face; the latter is represented by `sourceAtPort` with its whole phase/normal parameters. An outside-good point lies on an actual port or is strictly away from every hole and therefore lies in the actual outside open source. `union_chartMap_ranges` proves equality with the whole complement of the literal boundary. No cover, orientation, or manifold premise is added. For `n = 0`, the local/seam indices are empty and this proof covers the whole literal interior using the outside family, including the normal-zero and base-centre points.

### Derivative and sign transport

The final source applies the genuine chain rule to both differentiable coordinate parametrizations and the proved affine transition. The ordered coproduced frame is exactly left-composed by the same transition derivative. Multiplicativity of determinant and determinant `1` give equality of real determinants, hence equality of `frameSign`. `actual_overlap_frames` also verifies both transformed maps meet at the actual second coordinate using the complete overlap equation. The result is conditional on the displayed actual differentiability data, not on an assumed orientation-compatibility statement.

## Fresh kernel and axiom evidence

Command: `python3 research/finite_orientation_transitions_peer_review/verify.py`.

Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, arm64 Apple Darwin. All five raw dependencies and all four complete new sources were freshly compiled with exit code zero and empty diagnostics. All **50** public queries succeeded with axiom sets contained in `{propext, Classical.choice, Quot.sound}`. Forbidden-token and unresolved-import scans are empty.

The actual recursive import-header closure contains **5,076** source files; the before/after ledger tracks **5,117** files, including project/package configurations and frozen checker/manifest records. All hashes stayed fixed, and all frozen source/dependency hashes match. The machine result is `evidence/verification.json`; complete logs, public declaration list, fresh-object environment, audit source, and before/after ledgers are in the same evidence directory.

## Scope

This certifies the complete intrinsic-interior physical chart families and their actual derivative-frame sign compatibility. It does not prove oriented compatibility or differentiability of arbitrary compact half-space charts at the lateral boundary or corners. It does not identify a preferred framing, establish an invariant under arbitrary ambient perturbations, assert ambient isotopy, or complete Casson-handle standardness or the original four-dimensional recognition theorem.
