# Native p-chart radial defect: all-point scalar checkpoint

AUTHOR PROOF COMPLETE / ACTUAL OFFICIAL 4.35 PASS. The exact all-point derivative target is proved for the actual `Fin 5 → ℝ` Morse L2 norm, `CancelModel.dot`, and `CancelModel.axial`. The fixed vector `e` is arbitrary. Neither a unit-axis assumption nor a nonzero-point assumption is needed.

The public namespace is `Poincare4D.NativeRelativeCriticalSwap.NativePChartRadialDefect`. The definitions are

```lean
radialDefect e y = morseNorm 5 y^2 - axial e y * morseNorm 5 y
radialDefectRate e y v =
  2*dot y v - axial e v*morseNorm 5 y
    - axial e y*dot y v/morseNorm 5 y
```

`hasDerivAt_radialDefect e hy` takes only the true curve derivative `hy : HasDerivAt y v s` and supplies the derivative of the defect at every point. `hasDerivAt_radialDefect_at_zero e hy h0` supplies derivative zero when `h0 : y s = 0`. `radialDefectRate_zero` proves that the written rate also equals zero there. `radialDefectTarget_holds` proves the complete target frozen before the main proof.

The nonzero branch composes the existing Morse norm-square, axial and nonzero norm Fréchet derivatives with the actual curve derivative. At the origin, the private helper proves the quadratic estimate

```
|axial e z * morseNorm 5 z| ≤ morseNorm 5 e * morseNorm 5 z^2.
```

The existing derivative of the norm square is zero along a curve through zero. The weighted difference quotient for the axial-times-norm term is bounded by the corresponding norm-square residual multiplied by the fixed constant `morseNorm 5 e`. A squeeze argument proves its derivative is zero. The proof does not differentiate the norm at zero and does not take a desired norm derivative as a premise.

The direct existing supplier is `reference_cancel_model_native_port/source/NativeCancelModel.lean`: actual `dot` at line120, Cauchy–Schwarz `abs_dot_le` at171, `axial` at174, norm-square derivative at1006, nonzero norm derivative at1014 and axial derivative at1028. The mathematical route is the native Fin5 adaptation of the reference `Cancellation/Flow/CancelFlow.lean` lines1550–1602. The reference uses the unit axis from its constants; this proof retains the constant `morseNorm 5 e` in the origin estimate and therefore proves the arbitrary-axis version. No new mathematical novelty is claimed. The selected reference/source and existing native object hashes are recorded in `environment/FROZEN_INPUTS.json`; no old proof bank was rebuilt.

## Verification

- Target001: actual official Lean4.35.0 clean exit0. Frozen target source SHA256 `c4aec737fbc8884c8f53bdf51aef7a316e1bf0babd20743d4fe481ed791df984`.
- Main002: actual official Lean4.35.0 clean exit0. Main source SHA256 `5a61fe64c82fd0572e5309cbf76431f6f689b2d3f40cff766d57302588705aad`.
- Audit001: actual official Lean4.35.0 clean exit0. Module-index census covers all12 declarations owned by the target/main modules, including private and generated declarations: target6 + main6. All use only `propext`, `Classical.choice`, `Quot.sound`; none is an axiom, unsafe, partial, or has an `implementedBy` override.
- The same audit separately checks the exact target example and an actual crossing curve `t ↦ (t-s) • v`, whose radial defect has derivative zero at `s`. Both examples pass the same axiom and safety checks. There is no nonzero assumption on `e` or `v`.
- Main001 failed only because a rewrite of an absolute value of a square was underspecified. Its full source snapshot, diagnostic log and receipt are preserved. Main002 makes that term explicit. No failure was discarded.
- Every attempt has a source snapshot and a source-bound wrapper receipt recording actual command, exit, time, source hashes before/after, environment hash, log hash and successful object hash. `environment/freeze.py` validates those receipts and selected frozen inputs before writing `READY.json`.

This checkpoint proves a scalar derivative formula. It does not yet specialize that formula to the actual cancellation flow or prove any rate sign, monotonicity, Lyapunov inequality, finite exit, Good record, or cancellation theorem. The next real consumer may compose `hasDerivAt_radialDefect` with the actual p-chart coordinate derivative and then use the separately supplied p-field model and missing quantitative hypotheses. Independent semantic review is PENDING. Human expert review is NOT_REVIEWED. The original theorem remains NOT_COMPLETE.
