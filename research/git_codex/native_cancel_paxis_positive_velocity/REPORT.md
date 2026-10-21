# Actual positive p-axis velocity, including the origin

AUTHOR PROOF COMPLETE; actual official Lean4.35.0 Target001 and Main003 passed. This proves the frozen same-original-W/D/F/C/K/Good target: whenever `morseNorm 5 y ≤ C.data.ρB` and the genuine nonnormalized `NativePChartRadialDefect.radialDefect C.e₁ y = 0`, the actual same-field p-coordinate velocity satisfies

```lean
0 < CancelModel.axial C.e₁
  (PChartFlowRates.actualPVelocity
    (GoodCancelConsts.parameters C K hg hε hchart hlt) y)
```

The point y=0 is included. The target takes only original native smooth/positive/chart/gap data, SAME C/K and explicit already-produced Good G. It has no positive-rate, zero-Z, norm-derivative, nonzero, successful-flow or Boundaryless input.

## Public API and actual proof

Namespace `Poincare4D.NativeRelativeCriticalSwap.PAxisPositiveVelocity`:

- `axis_of_radialDefect_zero e he hR` proves `y = morseNorm 5 y • e`, including zero, for an actual unit L2 axis. At nonzero y it uses the actual norm factor and existing `CancelModel.axialDefect_eq_zero_iff`; zero is explicit.
- `axial_velocity_positive_of_axis` is stronger than the requested target: on the raw original data and same C/K, it needs only `N(y) ≤ ρB` and that genuine positive-axis identity. It needs no Good G.
- `nativePAxisPositiveVelocityTarget_holds` applies those two producers to the exact frozen R=0 target. It preserves G in the original requested interface and does not use G as a hidden positive-rate certificate.

The proof is the actual native counterpart of reference `Cancellation/Flow/CancelFlow.lean:1697–1774`, with `R=0` identifying the axis as in reference1529–1548. It reuses Claude's existing `PBallNonzero.pb_axis_vec` and `pb_pi_of_axis_band`, and the native `CancelModel.axis_ineq_p`; no nonzero vector is silently upgraded to a positive scalar.

All chart/radius/level facts come from original DS184 buffers and the same C's canonical equations. The true p-level formula supplies `g(χp y)=gp+N(y)^2/2`. The same original entry and actual index-zero flow rays identify the actual projection with `χq u₀` whenever the axis point lies in the actual regular band.

- On the actual oriented tube, that projection implies actual ζ=0 by the public original-coordinate inverse theorem. The genuine `TransverseField.Z_eq_zero_iff` then gives actual Z=0 and hence the actual p-chart transverse velocity0. The β cutoff is literally1.
- Outside the actual oriented tube, a nonzero middle plateau would put the point in the regular band. Its genuine positive-axis projection would then put it back in the same actual tube, with the orientation computed from `C.sigma_forward`. This contradiction proves that the actual middle plateau is0, rather than assuming it.
- The actual p-support cutoff and plateau add to1 on the whole closed ρB ball. The literal p velocity therefore reduces to the already established scalar axis formula. On the tube the strict `axis_ineq_p` applies, using `0<theta*N<mprime`; outside it `mprime-theta*N>0` applies directly. The latter case also includes the origin and proves its strict positivity.

## Verification and preserved attempts

Main001 failed on a Morse-norm lemma namespace, an over-eager rewrite, missing explicit field positivity for a tactic, and a folded preimage rewrite; all actual geometry and scalar proofs were retained. Main002 left only the namespace correction to `CancelModel.morseNorm_pos`. Main003 is the complete clean actual proof and prints only `propext`, `Classical.choice`, `Quot.sound`. Every attempt's pre-execution source snapshot, command, source hashes before/after, stdout, exit, timestamps and successful object hash are preserved in `build/`.

The sole new-owned audit covers target/main module indices including private/generated declarations, rejects nonstandard transitive axioms and axiom/unsafe/partial/implementedBy declarations, and separately checks an exact original-target example and a strict actual origin example. The final count/result and source hashes are recorded in READY and the audit log. No old proof bank was rebuilt.

This is a pointwise positive-axis velocity producer, not finite exit or entry to the middle tube. The next actual consumer is the Lyapunov-pair argument on the same S's compact p-inner-angular region (reference1784–1815), together with Claude's independently supplied radial-rate sign and zero-set conclusion. Independent semantic review PENDING; human expert NOT_REVIEWED. No cancellation, DET, product or final theorem is asserted.
