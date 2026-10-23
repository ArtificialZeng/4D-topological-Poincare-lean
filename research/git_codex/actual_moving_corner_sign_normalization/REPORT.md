# One moving-source reflection normalizes both actual corner signs

Task: CX-ACTUAL-MOVING-CORNER-SIGN-NORMALIZATION.
Role: proof author; this is not an independent review.

## Exact result

`Poincare4D.ActualMovingCornerSignNormalization.movingCornerSignNormalization`
proves the frozen `movingCornerSignNormalizationTarget`. The literal theorem
`moving_corner_sign_normalization` repeats its entire telescope, with a kernel
check that the types are definitionally equal and that no premise was added.

The input consists of arbitrary actual maps `δ χ σ : Plane → FourSpace`, the
moving source's open domain `Uχ`, inclusion of the real interval `[-1,1]` in that
domain, local smoothness of `χ` there, and positivity of the product of the two
actual corner volumes. No global smoothness of `χ` is assumed; no smoothness or
replacement data for `δ` or `σ` is required.

The output chooses **one** `R : Plane ≃L[ℝ] Plane`, either the identity or complex
conjugation, and uses `χ ∘ R` at both endpoints and everywhere along the arc.
It fixes every real parameter, preserves clean three-column independence on the
whole closed arc, transports smoothness to the actual open set `R ⁻¹' Uχ`, and
makes both actual corner volumes strictly positive. The disk `δ` and stationary
map `σ` stay unchanged.

## Mechanism and reusable API

All declarations below are in `Poincare4D.ActualMovingCornerSignNormalization`.

- `normalReflection_real`: conjugation fixes every real parameter.
- `fderiv_comp_normalReflection`: the complete derivative is the original
  derivative composed with real-linear conjugation, using only local smoothness.
- `normalReflection_fderiv_imag`: the moving imaginary derivative changes sign.
- `normalReflection_fderiv_real`: the real derivative stays unchanged.
- `boundaryColumns_normalReflection`: the first two disk columns stay literal;
  precisely the third, moving column changes sign.
- `volumeCovector_third_neg`, `cornerVolume_normalReflection`: the determinant
  changes sign once, with the stationary fourth vector unchanged.
- `linearIndependent_third_neg`, `cleanColumns_normalReflection`: multiplying
  the third column by the unit `-1` preserves independence.

`mul_pos_iff` divides the input into two positive volumes or two negative
volumes. The first case selects identity; the second selects conjugation. The
choice is not made separately at the endpoints.

## Consumer and residual obligations

The exact next consumer is
`Poincare4D.ActualLocalCircularBandPair.localCircularBandPairTarget`, whose two
positive-volume assumptions are supplied by this result, and whose moving
smoothness/clean-column assumptions are transported to `χ ∘ R`.

The original geometric producer must still supply the positive product of the
two corner volumes and the actual clean-column hypotheses. This package does
not prove those geometric inputs. It does not itself transport an entire
partial-diffeomorphism record, prove prescribed Whitney framing, produce an
embedded Whitney disk, establish DET, cancel handles, or prove the original
Poincaré theorem. The same real-axis parameter and the same two unmodified maps
are mathematically visible in the frozen statement.

## Prior-art reuse

The existing `StationaryCornerGauge.exists_circle_corner_gauge` normalizes the
fourth, stationary vector. That is not the requested change of the third,
moving column. This package reuses the existing `boundaryColumns`,
`volumeCovector`, actual determinant and Lean alternating-map APIs; it does not
replace their definitions. It also uses the existing smooth chain rule and
unit-rescaling linear-independence theorem.

## Reproduction

Run `python3 environment/build.py MODULE` from any directory, with the absolute
path to this scope's builder, in the module order Target, Core, Main, Raw, Audit
(the complete names are in `VERIFICATION.json`). It invokes the pinned official
Lean 4.35.0, with the recorded dependency search path and bounded watchdog.
Source snapshots, logs, environment archives and receipts are retained.
`Core-001` succeeded with three unused-simp warnings; the final `Core-002`
removes exactly those unused arguments. No failed proof is erased.
