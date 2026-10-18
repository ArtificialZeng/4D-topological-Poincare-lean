# Actual outer-face charts in the standard half-space

Source: `research/compact_atlas_models/OuterFaceHalfSpace.lean`, namespace
`Poincare4D.OuterFaceHalfSpace`, frozen SHA-256
`2c10e6ef5e8c3c55935faff98b5c7e320a827f9e7c7664cdd4e17912b8ff1416`.
The whole 153-line source passed official stable Lean 4.35.0 with exit 0
and an empty diagnostic log. All **25** named public declarations passed
`#print axioms`, using only `propext`, `Classical.choice`, and `Quot.sound`.
Six selected source/dependency hashes stayed unchanged, including the
frozen actual `OuterFaceCharts.lean` SHA `fa6c333c…760dea`.
Logs, declaration/query files, hashes and machine-readable results are
preserved in this directory. No frozen main 135 source or other author's
research source was edited.

## Exact model and construction

The actual `FaceHalfSpace4` is `Ici 0 × (ℝ×(ℝ×ℝ))` with its inherited
subtype/product topology. `faceModel` is an explicit homeomorphism to
Mathlib's `EuclideanHalfSpace 4`, with coordinates

```
normal = deficit
tangent₁ = angle
tangent₂ = Cartesian₁
tangent₃ = Cartesian₂.
```

Its inverse reads exactly those four coordinates. Both inverse identities
and both continuity proofs are supplied directly.

For each of the frozen actual base-face and normal-face domains, the
coordinate map is `faceModel ∘ Subtype.val`. Their proved openness makes
these maps open embeddings. Their corresponding coordinate
`OpenPartialHomeomorph`s have source `univ`.

The source domains are not assumed nonempty: the base-face domain contains
the actual zero-deficit, zero-angle, zero Cartesian normal point, and the
normal-face domain contains the actual Cartesian base point `2`, zero
normal deficit and zero angle. The base point `2` is strictly inside the
original base annulus `(3/2,3)`.

`baseFaceChartH4 negative c` and `normalFaceChartH4 negative c` lift these
coordinate charts through the original proved actual open face embeddings
into `GlobalSelfPlumbing.Space negative`. The `_source` lemmas identify
their sources **exactly** with `range (baseFaceChart negative c)` and
`range (normalFaceChart negative c)`. The `_apply` and `_normal` formulas
show that the original geometric points and actual deficit coordinates are
preserved by this model change.

## Actual coverage interfaces

The file proves, without a coverage premise:

* `exists_baseFaceChartH4 negative p hbase hnormal`: any actual outside
  representative with base norm `3` and normal norm strictly less than
  `normalRadius` lies in the source of some base-face H4 chart. The normal
  vector may be zero; its two coordinates remain Cartesian.
* `exists_normalFaceChartH4 negative p hbase hbase2 hnormal`: if the base
  norm is `<3` and `≥2` and the normal norm is `normalRadius`, the actual
  outside point lies in some normal-face H4 chart source.
* `exists_normalFaceChartH4_radius_two` explicitly specializes the second
  statement to base norm exactly `2`.

These are direct consumers of the frozen actual constructions
`covers_outer_base_face` and `covers_outer_normal_face`, which supply the
phase centre and true source point. No generic desired chart, local
injectivity, or coverage conclusion is introduced as an input field.

These are two actual ambient chart families. This file does not assume or
register an atlas on the whole compact plumbing space, and does not prove
finite-stage manifold or attachment framing statements. Whole-space
coverage and atlas assembly remain separate consumers.

## Reproduction

From `stable435/formal`, with official stable Lean 4.35.0 on `PATH`:

```sh
export LEAN_PATH="$PWD/../../research/plumbing_corner:$PWD/../../research/plumbing_outer_faces:$PWD/../../research/compact_atlas_models${LEAN_PATH:+:$LEAN_PATH}"
lake env lean --root=../../research/compact_atlas_models \
  ../../research/compact_atlas_models/OuterFaceHalfSpace.lean \
  -o ../../research/compact_atlas_models/OuterFaceHalfSpace.olean
lake env lean --root=../../research/compact_atlas_models/outer_face_half_space \
  ../../research/compact_atlas_models/outer_face_half_space/AxiomAudit.lean
```
