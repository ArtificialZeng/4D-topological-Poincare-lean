# DS197 report — actual strict negative q coefficient

## Status

- Exact target `Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveNegativeTargets.nativeQPositiveNegativeTarget` is PROVED from the frozen own target source.
- Main source: `source/NativeQPositiveNegative.lean`; official compile rc0 (`build/NativeQPositiveNegative-001.json`, empty log).
- Frozen audit rc0 (`build/Audit-001.json`): `DS197_ALL_OWNED_STD3_SAFETY_PASS` and `DS197_EXACT_QPOSITIVE_NEGATIVE_PROOF`.
- Owned declarations audited: 6 in `NativeQPositiveNegativeTarget`, 4 in `NativeQPositiveNegative` (10 total). Axioms are only `propext`, `Classical.choice`, `Quot.sound`; no owned axiom, unsafe, partial, or implementedBy declaration.
- Original Poincaré theorem: NOT_COMPLETE. Human review: NOT_REVIEWED.

## Actual proved scope

1. `Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveNegativeTargets.coefficient_core_neg`
   A pure real-number theorem with exactly the hypotheses of DS189
   `coefficient_core_ne_zero` and the identical written coefficient:
   `-θ + -(2*A*(-θ)) + 2*(lam*B)*((-κ)*(u/(u+v))) < 0`.
   - `A ≤ 1/2`: the coefficient is proved nonpositive, then combined with the
     existing DS189 `coefficient_core_ne_zero` to obtain strict negativity.
     The sign is not inferred from nonzero alone.
   - `A > 1/2`: `A ≠ 0` gives `B = 1`; multiplying by the positive `u+v`
     turns the claim into `θ*(2*A-1)*(u+v) - 2*lam*κ*u < 0`. The reference
     comparison gives `left ≤ 1` and `right > 4`, hence strict negativity.

2. `Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveNegativeTargets.qPositiveCoefficient_neg_of_actual`
   The exact DS189 raw substitution, with the final `≠ 0` strengthened to
   `< 0`, on the actual same `NativeMiddleField.Parameters D F hq`:
   from `0 < M.ν - M.η`, `1 < M.lam*(M.ν-M.η)`, and the actual CP1
   negative-square/positive-square gap, it derives
   `qPositiveCoefficient M y < 0`.

3. `Poincare4D.NativeRelativeCriticalSwap.NativeQPositiveNegativeTargets.nativeQPositiveNegativeTarget_proof`
   Proves the frozen target verbatim: the original physical-boundary
   `W`/raw `D`/`F`/`g`/SAME `C`, original q ball `morseNorm 5 y^2 < 3*ε`,
   oriented middle tube, and the actual canonical `C.middleParameters`.
   No sign, Good, Boundaryless, nonaxis, or escape certificate is assumed.
   Every original target assumption and axis is retained.

## Original reference port

Primary reference: `CancelFlowQ.lean:406–463`, `qDampingCoefficient_pos`.
That reference establishes positivity of its damping coefficient, i.e. the
opposite sign of the native `qPositiveCoefficient`. Only its real-number
inequality argument was ported and sign-reversed:

- the `A ≤ 1/2` nonpositive split plus nonzero conclusion;
- the `A > 1/2` case with `B = 1`, positive `u+v` multiplication, `left ≤ 1`
  from `θ*(u+v) ≤ 1`, and `right > 4` from `u > 2*d`, `lam*d > 1`, `κ ≥ 1`.

The reference's `Boundaryless`/index-pair API was not imported and was not
instantiated on original `W`. The DS189 actual raw substitution and existing
helpers (`theta_mul_morseNorm_sq_le`, `negPart_sq_gt_posPart_sq_add`,
`one_le_kappa`, `coefficient_core_ne_zero`) were reused unchanged.

## Failed attempts and process notes

- No failed compile attempts: the first actual `NativeQPositiveNegative`
  compile returned rc0 and the frozen audit returned rc0.
- No API search, no throwaway probe file, no wrapper-only build, no old-bank
  rebuild, no old-bank audit, and no hash census were performed.
- No target, predecessor, foreign scope, shared state, Git state, UI, model,
  or account/payment setup was modified. Root host retains commits/launches.

## Next missing input

The strict negative q coefficient is now available. The next missing input is
the use of this actual sign together with the DS196 recovered same-field
scalar rates for q-region Lyapunov control. No finite exit, Good set,
Boundaryless index-pair conclusion, cancellation, or the original Poincaré
theorem is proved here.
