# CX-RESUME-C3-SUPPORTED-ROUNDING

Author: Codex-3, `agent/codex-3`; exclusive scope `actual_c3_supported_rounding`.
Exact authority: integration `371189756` TASK.md. Target freeze `8fec9b8e3` was
compiled before Core. Import `SupportedMain`, namespace
`Poincare4D.ActualC3SupportedRounding`.

## Exact result

The original map is the existing `ActualC3NegativeNativeReadout.negativePhysical`,
identified by Claude's compiled `ActualC3SmoothCrease.creaseMap_max`.
For eps=1/1024 and q=r-1/8, this packet defines exactly

```
chi(t) = smoothTransition(64*t-5) * smoothTransition(11-64*t)
beta(s,t,q) = (1-s*chi(t))*max(q,0) + s*chi(t)*smoothCrease(eps,q)
H(s,x) = ActualC3SmoothCrease.creaseMap (beta(s,x.1)) x
K = {x | 5/64 <= x.1 <= 11/64 and |x.2-1/8| <= eps}.
```

All frozen obligations are discharged:

- `chi_contDiff`, `chi_bounds`, `chi_zero_outside`, `chi_one`: smooth cutoff,
  values in [0,1], zero at/outside [5/64,11/64], identically one on [6/64,10/64].
- `isCompact_K`, `K_subset_readoutRect`, `center_mem_K`: compact actual support
  strictly inside the original readout rectangle, containing (1/8,1/8).
- `beta_bound`: for every s in I and all t,q, `|beta s t q| <= |q|`, derived by
  convex weights and the compiled scalar bound, without an assumed point bound.
- `continuous_H`: joint continuity on `I × (ℝ × ℝ)`.
- `H_zero`: equality to the original negativePhysical at time zero for ALL x.
- `H_eq_original_outside`: pointwise equality to the same original map outside
  K at EVERY homotopy time.
- `H_one_core`: on the central time band [6/64,10/64], the final map is exactly
  the existing `creaseMap (smoothCrease eps)`.

The terminal is `supportedRoundingTarget_holds`; `supportedRounding_raw` repeats
its literal full type and consumes it. The original source chart and native
codomain are intentionally not substituted by a synthetic domain model here:
root consumes this explicit coordinate homotopy through those actual producers.

## Actual validation

Final official Lean 4.35 receipts: Target001, Core002, Main001, Audit001, all exit 0,
zero warnings. Source hashes and log hashes are checked against the successful
receipts. 40 owned declarations, including 11 generated and 0 private, pass std3
and safety checks. No owned axiom/unsafe/partial/implementedBy; transitive closure
29,086 contains no unsafe constants and explicitly counts 5 existing core
implementedBy annotations. The gate requires actual uses of Claude's original-map
identity, scalar agreement/bound, and all new support/continuity suppliers.

This is author validation. No independent semantic review is claimed.

## Consumer, mathematical source, and limits

Direct compiled suppliers: Claude `2a40bbb87`, original native negative readout
`156b155e9`. The calculation is an explicit relative local regularization of this
finite-stage model; Freedman 1982 printed pp.385/388 provide its context, not a
citation for an unproved blanket smoothing theorem.

Root owns gluing through Claude's genuine original negative disk chart and the
native port/off-spine assembly. No duplicate native bounds or rank proof is
created here. The already proved rank module remains a separate supplier.

The amplitude cutoff retains the original max crease wherever chi is not 1.
Thus this packet proves a compactly supported CONTINUOUS homotopy and identifies
the regularized smaller core. It does not assert that every H_s, the final map on
all x, or the global original disk is smooth. It is not an ambient isotopy,
relative time-seam smoothing, a global immersion, prescribed framing, Whitney/DET,
handle cancellation, or the original Poincare theorem.
