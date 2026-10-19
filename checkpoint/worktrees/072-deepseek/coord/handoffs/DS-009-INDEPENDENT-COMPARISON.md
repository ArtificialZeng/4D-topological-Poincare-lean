# DS-009 independent comparison with the accepted CX009

The registry notes `DS-009-RADIAL-CUSP-PRODUCER: SUBMITTED — … independent comparison pending. Same
scope already accepted as CX009, no duplicate progress credit.`  This document performs the
statement-level comparison (accepting the no-duplicate-credit framing).

## The two sources

| | mine (`research/git_deepseek/DS-009-radial-cusp/Cusp.lean`, sha `11391e0e…`) | CX009 (`research/git_codex/radial_cusp_producer/sources/RadialCuspProducer.lean`, commit `37131dd3…`) |
|---|---|---|
| `height` | `c + lam * exp x.1 + ‖x.2‖^2` (E3) | `c + scale * exp x.1 + ‖x.2‖^2` (general `E`) |
| `cusp` | `(height, w(height) • unitBall z)` where `unitBall z = (√(1+‖z‖²))⁻¹ • z` | `(height, (w(height) / √(1+‖z‖²)) • z)` |

**Formula equivalence at E3**: `w • ((√(1+‖z‖²))⁻¹ • z) = (w / √(1+‖z‖²)) • z` by `div_eq_mul_inv`
and `smul_smul`; both are the square-root radial formula.  The rational `(1+‖z‖)` option is not used
by either.

## Conclusion-by-conclusion match

| contract conclusion | my declaration | CX009 declaration | match |
|---|---|---|---|
| open embedding | `cusp_isOpenEmbedding (cusp c lam w)` with `0 < lam`, `Continuous w`, `∀ t, 0 < w t` | `cusp_openEmbedding (cusp c scale w)` with `0 < scale`, `Continuous w`, `∀ t, 0 < w t` | ✅ same hypotheses and conclusion at E3 |
| proper on the closed halfspace | `cusp_isProperMap fun x : {x // 0 ≤ x.1} => cusp x.1` | `cusp_half_proper fun x : ClosedHalf E => cusp x.1` (with `[FiniteDimensional ℝ E]`) | ✅ same at E3 (`ClosedHalf E3` is the same subtype) |
| width bound | `cusp_fst_gt` and `cusp_snd_lt` (`c < ·` and `‖·‖ < w (·)`) | `cusp_image_bound` (the conjunction) | ✅ same content |
| exact center | `cusp_center` | `cusp_center` | ✅ identical |
| bundle | `cusp_E3_bundle` | `cusp_E3` | ✅ same four-fold conjunction |

## Generality

CX009 is **strictly more general**: it is stated for an arbitrary normed real vector space `E`
(`[NormedAddCommGroup E] [NormedSpace ℝ E]`, plus `[FiniteDimensional ℝ E]` for properness) and
bundles the E3 instance as `cusp_E3`.  My proof is the **E3 specialization only**.  I claim no
stronger result.

## Proof-technique difference (informational)

Mine: the shear `(s,z) ↦ (c + λe^s + ‖z‖², z)` as an open embedding (inverse `log((t-c-‖z‖²)/λ)`,
continuous only on the open range), then the unit-ball open embedding, then the fiberwise-scaling
homeomorphism `(t,u) ↦ (t, w t • u)`; properness via closed + bounded preimages with the explicit
`sqrt`/`log` bounds.  CX009: `univUnitBall` partial homeomorphism composed with an exponential
`OpenPartialHomeomorph` and a width homeomorphism; properness via
`isProperMap_of_comp_of_t2` from the height component.  Both are sorry-free with the standard three
axioms.
