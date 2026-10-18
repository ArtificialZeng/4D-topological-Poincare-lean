# Independent review: boundary winding and actual signed count

Reviewer: `cell_stretching`. Author of the reviewed source: root agent. **PASS**, 2026-10-16. No author or canonical source was edited.

Frozen source: `research/boundary_winding_count/BoundaryWindingCount.lean`, SHA-256 `4eb2580ab54ac156de5918daf298ff9ed6f81c5dac93cb0f16da10dbc653932a`, nine public declarations. The final whole source, including both final actual-geometry bridges, was read before the independent gate.

## Mathematical contract review

No blocker or requested correction was found.

1. `boundaryMap` is the literal bounded normal section restricted to the entire actual outer source circle, parametrized by the existing homeomorphism `BoundaryTubeMarking.circleCoordinate`. Continuity follows from the genuine section restriction and circle homeomorphism. Membership in the punctured target disk uses the field's actual norm bound and boundary nonvanishing. `boundaryMap_apply` and `boundaryMap_canonical` retain complete pointwise formulas, not only a central value or loop class.
2. `actual_push_boundary` identifies this peripheral curve with the actual pushed disk's boundary at every circle parameter, in the original quotient space. It applies the full section-push outer-circle formula; it does not infer the boundary identification from a homotopy class.
3. `loopOfMap_corrected` proves equality of actual paths with the pre-existing corrected boundary loop by pointwise use of the canonical positive circle parameter. `corrected_boundary_actualNormal` identifies the corrected normal section with the actual field over every outer-sphere point. These are exact endpoint bridges.
4. `peripheralParallel_homotopic_corrected` has a homotopy **in the actual immersed-core complement subtype**. The raw dependency `ActualPeripheralHomotopy` proves all outer marked points with nonzero normal coordinate avoid the actual core; its joint homotopy uses those same nonzero coordinates throughout. Thus this endpoint is stronger than an ambient-space homotopy, but it still does not claim an ambient isotopy, a framed isotopy, or a preferred longitude theorem.
5. The general signed-count comparison explicitly assumes a common punctured-disk basepoint `v` and both endpoint equalities `hα`, `hβ`. Equality of native winding is converted by the actual punctured-disk loop classification into a jointly continuous, nonzero boundary homotopy. The canonical readouts convert its endpoints to the original `f` and `g`, after which the previously checked normal-graph count invariance applies.
6. The zero-count consumer explicitly restricts the reference to `a > 0`, `a ≤ normalRadius`, with `hbase` stating that the actual field boundary map at zero equals that positive reference point. It also assumes the actual loop winding equals the previously computed `exponent negative`; this integer condition is not inferred from an arbitrary field, imposed as a preferred-framing definition, or replaced by a desired zero count.
7. Bounds, equality to the same nonzero normal parameter on the whole closed hole pieces, finite actual zero sets, and differentiability with nonzero real derivative determinant at every zero remain explicit where the signed-count theorem needs them. Only endpoint fields are required to be finite and regular. The boundary homotopy need not extend to an admissible family of pushed disks, and no such claim is made.
8. The final proof compares the general field's actual normal index with the explicitly corrected field's index via that constructed boundary homotopy. It then uses the already computed corrected index and the two actual crossing contributions. It does not need to assume a general formula identifying homological ball degree with native winding; there is no circular reliance on that still separate comparison.

The verified scope is the specified single-kink bounded, hole-constant normal-graph class, with the stated common-base or positive-reference conditions. It is not arbitrary ambient perturbation invariance, a general preferred longitude identification, finite-tree framing compatibility, Casson-handle standardness, or the original complete Poincare theorem.

## Independent kernel and provenance checks

Reproduce from the project root:

```sh
python3 research/boundary_winding_count_peer_review/verify.py
```

The author's final PASS record and source freeze were checked before this run. Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, independently compiled `NormalLoopClassification`, `BoundaryNormalHomotopy`, and `ActualPeripheralHomotopy` into this review's private `objects/`, then compiled the complete frozen consumer using those fresh objects. All four full-source logs were empty. No author research object was reused.

All nine public declarations were independently scanned and matched with the author's list, then queried in `evidence/AxiomAudit.lean`. All queries passed with only `Classical.choice`, `Quot.sound`, and `propext`. Forbidden-token and unresolved-import scans were empty. All 5,337 actual recursive import-header source hashes and 40 additional configuration, manifest, checker, and semantic-read records were unchanged: 5,377 tracked hashes in total. The source and all three frozen raw dependency hashes matched their manifests.

The reviewer previously authored the canonical general index/invariance dependencies. Those are dependency inputs with their own separate independent reviews by the root; they are not counted as self-peer results here. The present independent review concerns the root-authored nine-declaration consumer. Geometry's three raw dependencies were freshly rebuilt here and have a separate author/peer review record for their own public declarations.

Complete commands, environment, logs, declaration queries, and before/after hashes are under `evidence/`. Machine-readable endpoint: `evidence/verification.json`.
