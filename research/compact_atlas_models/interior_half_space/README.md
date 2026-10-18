# Actual interior half-space charts

Source: `research/compact_atlas_models/InteriorHalfSpace.lean`, namespace
`Poincare4D.InteriorHalfSpace`, frozen SHA-256
`b46c0581809c03c3b6277b14a4810f09a94f7469184a4734d86c7504f1a3f1e7`.
The entire 220-line source was checked with official stable Lean 4.35.0,
exit 0 and empty diagnostics. All **34** named public declarations were
queried independently of elaboration using `#print axioms`; only `propext`,
`Classical.choice`, and `Quot.sound` occur. Five selected source/dependency
hashes stayed unchanged. See the logs, query source, declaration list,
before/after hashes and `verification.json` in this directory.

The file only adds research source. It edits no frozen main 135 module,
aggregate, original reference, `sources/` file, or other author's source.

## Actual model construction

`euclideanProduct : E4 ≃L[ℝ] ℝ × E3` is an explicit continuous linear
equivalence. It sends a vector to its coordinate zero and `Fin.tail`; its
inverse is exactly `Fin.cons`.

`positiveLineHomeomorph` sends a real number to the one-dimensional
half-space vector with coordinate `exp x`. Its target is the actual open
subset of `H1` with strictly positive coordinate. Its inverse is exactly
`log` of that coordinate, and the positive target property is used to prove
the inverse identity and continuity of log.

The proved open embedding `modelEmbedding : E4 → H4` composes this
coordinatewise exponential with the frozen actual `HalfSpaceCollar.halfProduct`.
It satisfies the full formulas

```
(modelEmbedding x).val 0      = exp (x 0)
(modelEmbedding x).val j.succ = x j.succ.
```

`range_modelEmbedding` proves that its range is exactly the strict interior
`{q : H4 | 0 < q.val 0}`. The reverse direction constructs the actual preimage
using log and the unchanged three tangent coordinates. The fully defined
`modelChart : OpenPartialHomeomorph E4 H4` has **source `univ`** and exactly
that strict-interior target.

For any actual Euclidean chart `e : OpenPartialHomeomorph X E4`,
`convertChart e = e.trans modelChart` and `convertChart_source` proves its
source is exactly `e.source`. Its normal coordinate is strictly positive.
No `ChartedSpace` or atlas structure on `X` is an input to this generic step.

## Actual compact-plumbing consumer

`ambientChart negative i` first converts each frozen
`GlobalPlumbingInteriorAtlas.atlasChart negative i`, then lifts it through
the proved actual open inclusion of `InteriorSpace negative` into the
original `GlobalSelfPlumbing.Space negative`.

`ambientChart_source` identifies its source with the range of the original
actual local, outside, or either seam chart. These are subsets of the actual
intrinsic interior. `ambientChart_apply` gives the converted formula at
every actual interior point, and `ambientChart_normal_pos` proves strict
positive half-space height on each ambient chart source.

The exact endpoint is

```
iUnion_ambientChart_source negative :
  (⋃ i, (ambientChart negative i).source) =
    GlobalPlumbingInterior.interiorSet negative.
```

This uses the already proved actual Euclidean interior coverage; coverage
is not an additional hypothesis. It is a family of actual ambient
half-space charts covering the **whole intrinsic interior**. This file
neither assumes nor constructs a whole compact plumbing atlas or a finite
stage manifold-with-boundary, and claims no attachment-edge or framing
result. All these images lie in the strictly positive part of the standard
half-space model.

## Reproduction

From `stable435/formal`, with official Lean 4.35.0 on `PATH`, include both
research module roots in `LEAN_PATH`:

```sh
export LEAN_PATH="$PWD/../../research/halfspace_collar:$PWD/../../research/compact_atlas_models${LEAN_PATH:+:$LEAN_PATH}"
lake env lean --root=../../research/compact_atlas_models \
  ../../research/compact_atlas_models/InteriorHalfSpace.lean \
  -o ../../research/compact_atlas_models/InteriorHalfSpace.olean
lake env lean --root=../../research/compact_atlas_models/interior_half_space \
  ../../research/compact_atlas_models/interior_half_space/AxiomAudit.lean
```

The source is frozen for a fresh independent semantic/kernel gate before
any main-library promotion or whole-atlas assembly.
