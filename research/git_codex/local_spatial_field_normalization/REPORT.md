# Local normalization of a joint-smooth spatial seed

Task `LOCAL-SPATIAL-FIELD-NORMALIZATION`; Codex scope only in this directory.
No original-Poincaré progress estimate or architecture was changed.

## Exact inputs and output

Let `I` be any real model with corners, `X` an `IsManifold I ∞ X`,
`F : X × ℝ → ℝ` globally jointly C∞, `O` open, and
`V : (z : X × ℝ) → TangentSpace I z.1` a section jointly C∞ only on O.
Assume `z₀ ∈ O` and the single actual scalar

```
spatialRate I F V z₀ = d_x(F(_, z₀.2)) at z₀.1 applied to V z₀
```

is nonzero. `exists_local_normalization` actually produces an open
neighborhood O' of z₀ contained in O and proves joint C∞ of the explicit

```
normalizedField I F V z = -(spatialRate I F V z)⁻¹ • V z
```

on O', with spatial rate exactly -1 there. O' is the actual intersection
`O ∩ spatialRate ⁻¹' ({0}ᶜ)`. No nonzero-rate hypothesis on an entire
neighborhood is an input to this theorem; continuity produces it.
`normalizedField_smoothOn` is the auxiliary lemma where that derived local
nonvanishing condition is consumed, not an extra final input.

`exists_local_horizontal_normalization` gives the same conclusion directly
as a joint-smooth product tangent section `(normalizedField z, 0)`.
Thus the parameter component is literally zero. The original manifold may
have boundary/corners; no interior-point, boundaryless, finite-dimensional,
Hausdorff, second-countable or paracompactness premise is added.

`normalizedField_height_zero_on` covers every function `height : X → ℝ`
and every set B: height tangency of V on `O ∩ B` is retained on `O' ∩ B`.
This is stronger than the requested smooth-height case: the algebraic
preservation uses only linearity of its actual manifold differential.

## Why the smooth-rate obligation is discharged

`horizontal_lift_smoothOn` generalizes the existing spatial-only lift to
genuinely parameter-dependent seeds using Mathlib's actual smooth
`equivTangentBundleProd.symm` and the real zero section.
`spatial_projection_smoothOn` extracts the actual spatial section via the
forward tangent-product equivalence.

`spatialRate_smoothOn` composes the horizontal lift with
`ContMDiff.contMDiff_tangentMap`, then the existing
`contMDiff_snd_tangentBundle_modelSpace`. The scalar is identified with the
actual slice differential by the already proved
`NativeComparisonTransport.spatial_rate`. Its smoothness is a theorem,
not a supplied hypothesis.

Scalar inversion is smooth on the produced nonzero locus. Mathlib's
`ContMDiffOn.smul_section` scales the genuine product tangent section;
spatial projection yields the desired normalized section. The rate and
height equations follow from actual linearity and inverse cancellation.

Mathematical/source provenance: elementary local vector-field
normalization; imported Mathlib
`Geometry/Manifold/ContMDiffMFDeriv.lean`,
`Geometry/Manifold/VectorBundle/ContMDiffSection.lean`,
`Geometry/Manifold/VectorBundle/Tangent.lean`, and the project's existing
`NativeComparisonTransport.spatial_rate`. No classical Freedman, smoothing,
DET, Whitney, or product theorem is postulated here.

## Verification and consumer

Use `environment.json` and `python3 compile.py SpatialRateSmooth
LocalSpatialNormalization Audit`. Actual commands, toolchain, source hashes,
exit codes and logs are committed; `Audit` covers every owned declaration,
including generated/private names, with only
`propext`, `Classical.choice`, `Quot.sound` and no custom axioms,
unsafe/partial or implementedBy declarations.

Root supplies the actual end seed V and its single nonzero rate from the
original native boundary geometry. This package does not assume that the
desired normalized field already exists. Root's actual seed construction,
global field gluing, flow, whole-upper comparison, cancellation and proper
product remain separate consumers. Only author verification is claimed.
