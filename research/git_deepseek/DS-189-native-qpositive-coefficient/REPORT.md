# DS189 — actual q-ball positive-coordinate coefficient: author report

## Result

The unchanged exact target

`Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveCoefficientTargets.nativeQPositiveCoefficientTarget`

is proved by

`Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveCoefficientTargets.nativeQPositiveCoefficientTarget_proof`

in `source/NativeQPositiveCoefficient.lean`, compiled by
`python3 environment/build.py NativeQPositiveCoefficient` (receipt
`build/NativeQPositiveCoefficient-003.json`, exit code 0).

The strict owned Audit (`source/Audit.lean`, compiled from
`environment/Audit.lean.txt`) passes: 16 owned declarations (target + main),
no owned axioms, no unsafe/partial/implementedBy declarations, all dependency
sets contained in `{propext, Classical.choice, Quot.sound}`, markers
`DS189_ALL_OWNED_STD3_SAFETY_PASS` and
`DS189_EXACT_QPOSITIVE_COEFFICIENT_PROOF` present. `#print axioms` of the final
theorem is exactly `[propext, Classical.choice, Quot.sound]`.

## Literal coefficient proved nonzero

For the SAME actual `CanonicalFullCancelConsts C`, the actual
`canonicalFieldParameters D F hp hq hg hε hchart hlt C`, `M = k.middle`, any
actual q-coordinate `y` with `morseNorm 5 y ^ 2 < 3*ε` and
`(D.chart q hq).χ y ∈ M.orientedTube`, the literal coefficient

`-θ + -(2*(M.β x*M.ψ x)*(-θ)) + 2*(M.lam*(M.β' x*M.ψ' x))*((-κ)*(u²/(u²+v²)))`

is nonzero, where `θ = ModelField.theta (D.chart q hq).r₀ y`,
`u² = ‖negPart (D.chart q hq).hk y‖²`,
`v² = ‖posPart (D.chart q hq).hk y‖²`, and
`κ = (2‖nativeTransverseZeta F hq M.c₂ x‖²+2M.ν)/(‖nativeTransverseZeta F hq M.c₂ x‖²+2M.ν)`.
No `posPart y ≠ 0`, `hstay`, zeta-scaling, qZ formula, desired sign/lower-bound,
positive-lambda or kappa-bound premise is assumed; all are derived from the
actual raw data.

## Proof route actually used

1. **CP1 normal form (no qZ theorem).** `morseNorm 5 y ^ 2 < 3*ε` and
   `8*ε < D.rm q hq ^ 2` with `0 < ε` give `morseNorm 5 y < D.rm q hq`, hence
   the raw chart normal form `(D.chart q hq).hnorm` applies. Combined with the
   oriented-tube height `g x < M.c₂ + M.η` and `M.c₂ = g q - M.ν`, the split
   normal form yields the literal
   `‖posPart hk y‖² + 2*(M.ν-M.η) < ‖negPart hk y‖²`, and therefore
   `0 < ‖negPart hk y‖²`. The gap `0 < M.ν-M.η` is consumed from the existing
   same-C lemma `C.middleParameters_nu_sub_eta_pos` (definitionally the actual
   `k.middle`), not assumed.
2. **CP2 bounds.** `1 ≤ κ` from nonnegativity of the actual zeta square and
   `M.hν`; `0 < M.lam` and `1 < M.lam*(M.ν-M.η)` from the existing same-C
   `middleParameters_lam_bound` plus `ν-η>0`; `A = M.β x*M.ψ x ∈ [0,1]`,
   `B = M.β' x*M.ψ' x ≥ 0`, and `A ≠ 0 → B = 1` from the existing actual
   `β'_eq_one_of_β_ne_zero` / `ψ'_eq_one_of_ψ_ne_zero`; the tiny
   `θ*(u²+v²) ≤ 1` is ported directly from
   `thetaDen = morseNorm² + r₀²*bump`, `bump ≥ 0`, `thetaDen_pos` (module-local
   `theta_mul_morseNorm_sq_le`).
3. **CP3 coefficient contradiction.** Reference `hK` split on `A ≤ 1/2` versus
   `A > 1/2`. In the first case the coefficient is a sum of two nonpositive
   terms; a proposed zero forces `A = 1/2`, then `B = 1`, and the second term
   forces `u²/(u²+v²) = 0`, contradicting `u²>0`. In the second case `B = 1`;
   multiplying a proposed zero by `u²+v²` gives
   `θ*(2A-1)*(u²+v²) = 2*λ*κ*u²`; the left side is `≤ 1` while the right side
   is `> 4` from `u² > v²+2(ν-η)`, `κ ≥ 1` and `λ*(ν-η) > 1`. Contradiction.

No qZ differential formula, hstay, zeta scaling or outside-axis geometry is
used. In particular this is independent of the unfinished actual qZ calculus.

## Attempts preserved

- `build/NativeQPositiveCoefficient-001.*`: failed (undeclared actual
  `D/F/hq` variable context plus a positivity placeholder in the kappa helper).
- `build/NativeQPositiveCoefficient-002.*`: failed (local instance had to be
  declared before the gradient-strip variables; multiplication
  parenthesization of the source coefficient).
- `build/NativeQPositiveCoefficient-003.*`: exit 0, no `sorry`/`admit`/axiom.
- `build/Audit-001.*`: exit 0 with both required DS189 markers.

All failed attempts are preserved as source snapshots, logs and receipts.

## Honest scope limits

This task proves ONLY the numerical coefficient nonzero statement above. It
does NOT prove the qZ differential formula, CP2/CP3 as separate tasks, the full
q-ball field-nonzero consumer, the outside-axis result, the cancellation
theorem, or the original Freedman theorem. Those flags remain false:
`qZ_not_proved_by_this_task`, `full_qBall_nonzero_not_proved_by_this_task`,
`cancellation_not_proved_by_this_task`, `original_theorem_NOT_COMPLETE`.
Human expert review: `NOT_REVIEWED`. Root owns registration/launch/commit.
