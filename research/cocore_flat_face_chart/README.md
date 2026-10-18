# Actual flat upper-face chart

This batch is authored by `supported_avoidance`. It uses the official Lean 4.35.0 environment and the already verified canonical boundary parameterization. It does not edit canonical, reference, configuration or earlier frozen sources.

## Precise object

The actual co-core is

`Cocore = Icc (-3) 3 × closedBall (0 : ℂ) (1/8)`.

Its complete boundary is the existing `CocoreBall.boundarySet`: height is `-3` or `3`, or the normal coordinate has norm `1/8`. This definition includes all face/side corner circles.

For **every** real `δ > 0` and every `z : ℂ`, put

- `g = max 1 (‖z‖/δ)`;
- `y = 3/g`;
- `n = ((normalRadius/δ)/g) • z`.

`FlatFaceCoordinates.coordinates` is an explicit homeomorphism from the entire complex plane to the positive-height open subset of this complete boundary. Its inverse is

`(δ/normalRadius * (3/y)) • n`.

The proofs establish the coordinate bounds, actual boundary membership, both inverse identities and both continuities. In the inverse proof, the whole boundary condition is used: positive height excludes the lower face, while either `y = 3` or `‖n‖ = normalRadius` determines the required maximum. There is no local-flatness or chart-existence hypothesis.

## Whole marked disk

For every point `w` of the **closed** radius-`δ` parameter disk,

`boundaryPoint hδ w = upperFace hδ w`,

where `upperFace hδ w` is literally `(3,(normalRadius/δ) • w)`. Thus the corner circle is included. `range_upperFace` proves that the disk covers the entire upper face; `boundaryPoint_mem_range_upperFace_iff` proves the exact whole-chart preimage.

`FlatFaceSphereChart` transports these coordinates by the canonical, already proved

`CocoreLateralChart.boundarySphereHomeomorph : boundarySet ≃ₜ sphere (0:E3) 1`.

The source plane uses precisely `Complex.orthonormalBasisOneI.repr`, giving `sphereChart` and a standard `OpenPartialHomeomorph` named `chart`, whose source is the whole Euclidean `E2`. Theorems `chart_closedDisk` and `sphereChart_closedBall` preserve every parameter point, rather than only asserting equality of images. `sphereChart_image_closedBall` and the exact preimage theorem additionally identify the complete face image.

The explicit lower endpoint `(-3,0)` determines `lowerPole`; the entire chart target avoids that pole.

## Scope

This batch proves an actual open boundary chart covering a complete standard upper face, including its corner circle. It does not identify the old lateral attachment disk with that face by a global sphere or ball homeomorphism. It does not assume or conclude a simultaneous marked pair extension, a dumbbell ball theorem, a Kirby zero-framing comparison, or any Casson-handle standardness statement.

## Reproduction and evidence

Run from the workspace root:

`python3 research/cocore_flat_face_chart/verify.py`

The checker creates new objects for both whole proof sources, then queries all 58 named public declarations. It resolves actual recursive import headers against canonical/reference/official packages (excluding hidden package directories), checks all source/configuration hashes before and after, checks the exact frozen proof hashes, scans comment-free proof source for prohibited proof escape tokens, and rejects warnings or unresolved imports. The record is `evidence/verification.json`. This author gate is not an independent peer review.
