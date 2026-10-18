# Independent review: actual full upper-face sphere chart

**FINAL PASS.** Both entire proof sources and all 58 public declarations (32 + 26) were read in full and independently freshly checked by `geometry_replacement`. No author, canonical, reference, configuration or previous frozen source was edited.

Final frozen sources:

- `research/cocore_flat_face_chart/FlatFaceCoordinates.lean`: `6b713edbd83b5d65be48905de5f505e82a195f98435fb65bc3800542f45461e5`
- `research/cocore_flat_face_chart/FlatFaceSphereChart.lean`: `2671ebbccf7330c2b8f80c97d35339f187b7e074a8226120ec0e0c41fe9b2c4e`

## Mathematical review

The explicit gauge `max 1 (norm z / δ)` is positive everywhere. For δ>0, the actual boundary coordinates `height = 3/gauge` and `normal = (normalRadius/δ/gauge) • z` lie on the literal co-core boundary: they are on the entire upper face for norm z≤δ and on its lateral boundary for norm z≥δ. They retain the corner circle at equality. This is a direct coordinate and boundary-predicate proof, not a manifold/chart hypothesis.

The full positive-height portion of the **whole** co-core boundary is proved open. The inverse is the explicit map `(δ/normalRadius * (3/height)) • normal`. Its gauge equality is derived by exhausting the literal boundary predicate: the height -3 branch is impossible, the height 3 branch gives the closed disk, and the normal-radius branch gives the positive-height lateral surface. The two actual inverse identities and both continuity directions hold for every δ>0, including the disk center and corner. Thus `coordinates` is a genuine whole-plane homeomorphism to that actual open half-boundary, and `boundaryPoint` is a genuine open embedding.

`upperFace` has the literal full parameterization `(3,(normalRadius/δ) • w)`, including every point of the closed complex disk edge. `boundaryPoint_closedDisk` preserves each parameter, `boundaryPoint_mem_range_upperFace_iff` recognizes the entire closed disk in the whole chart, and `range_upperFace` proves that this disk covers the **entire** original height-3 face. No assumed standard-face identification or disk tameness is substituted for these formulas.

The second source transports this actual open chart by the existing true whole-boundary-to-Euclidean-S² homeomorphism. That canonical dependency was already independently verified separately; this peer review's mathematical and public-query scope is the two new authored sources. The one plane identification is `Complex.orthonormalBasisOneI.repr`, the same ordered Euclidean complex isometry used by the actual endpoint-disk chart, with no independent choice of phase or coordinate permutation. The closed-ball pointwise formulas, whole-chart preimage equivalence and complete image equality are retained in E² coordinates.

The lower pole is the explicit boundary point with height -3 and normal 0. Every chart point has strictly positive height, proving that the pole is omitted. The final open partial homeomorphism has full Euclidean source. It does not claim that its target is the entire sphere minus that pole; the proved omission and closed-disk source inclusion are sufficient for the separate planar-extension consumer.

No mathematical defect or repair request was found.

## Independent formal evidence

Official Lean 4.35.0 freshly compiled both complete sources in order into this review's own objects, with exit 0 and empty diagnostic logs, then queried all 58 public declarations. Only `propext`, `Classical.choice`, and `Quot.sound` were observed. All 4995 actual import-header sources and all 5033 tracked source/configuration/provenance hashes remained unchanged. Both source freezes matched exactly. Forbidden proof tokens and unresolved imports were absent. Source resolution excludes hidden package directories, and the source/public checks used no author-generated objects for the two reviewed modules.

Evidence: `evidence/verification.json`, `evidence/AxiomAudit.lean`, whole-source and axiom logs, exact commands and environment, before/after hashes and fresh-object hashes. Full semantic-read hashes are retained separately.

## Scope

This is a genuine entire flat-face boundary chart and an exact full disk marking in the same actual co-core/S² model. It does not yet supply an actual endpoint-disk-to-flat-face whole-ball homeomorphism, identify the entire joining adjunction with a ball, prove ambient standard placement of the complete feet/tube configuration, or establish preferred longitude, Kirby zero framing or Casson-handle standardness. Those are separate consumers and geometric obligations.
