# DS130 exact affine excursion clock

DeepSeek supplies the narrow scalar calculus for the same-chart tube subarc clock
`gamma (l + (r - l) * t)` used by the actual original outside-tube consumer.  No
chart, frame, manifold, or negative-set enumeration input is used, and no import
of DS129 is needed for the scalar algebra.

## Exact definitions and results

`excursionClock l r t = l + (r - l) * t` is the affine clock, and

`excursionReparam phi l r t = phi (l + (r - l) * t)`

is the scalar level function after the clock change.

The mandatory chain-rule theorem is

`deriv_excursionReparam_eq : ContDiff ℝ 1 phi →
  deriv (excursionReparam phi l r) t = (r - l) * deriv phi (l + (r - l) * t)`.

The module also proves genuine `C¹` regularity of the reparametrized function,
the exact endpoint values at `t = 0, 1`, the exact endpoint derivative values
`(r-l) * deriv phi l` and `(r-l) * deriv phi r`, and the strict endpoint signs
under `l < r`, `deriv phi l < 0`, and `0 < deriv phi r`.

For negative excursions it proves the bundled actual-clock statement
`excursionReparam_negative_excursion`: from `l < r`, `phi l = a`, `phi r = a`,
`phi s < a` for all `s ∈ (l,r)`, and `deriv phi l < 0 < deriv phi r`, the
reparametrized function is `C¹`, equals `a` at both endpoints of `(0,1)`, is
strictly below `a` throughout `(0,1)`, and has derivative `< 0` at `0` and
`> 0` at `1`.

The affine clock sends the intervals exactly onto the tube parameter intervals,
not merely into them:

`excursionClock l r '' Icc 0 1 = Icc l r`,

`excursionClock l r '' Ioo 0 1 = Ioo l r`,

with the explicit inverse `s ↦ (s - l) / (r - l)` proved in both directions by
`excursionClock_inv_apply` and `excursionClock_apply_inv`.

## Official 4.35 primary build and all-owned audit

The primary module `AffineExcursionClock` compiled with the official Lean 4.35
toolchain in `environment/environment.json`: exit `0`, empty log, source hash
stable, receipt `build/AffineExcursionClock-003.json`.

`Audit.lean` checks every declaration owned by `AffineExcursionClock` (22
declarations, including generated equation lemmas).  All owned declarations use
only `[propext, Classical.choice, Quot.sound]`, and none is unsafe, partial,
`implementedBy`, or an axiom.  Audit receipt: `build/Audit-001.json`, exit `0`.
This is an author-compiled development candidate, not independent milestone
acceptance.

## Handoff

Root handles Git.  The next consumer is Codex `actual_original_outside_tube_pieces`
on the SAME tube subarcs `gamma (l + (r - l) * t)`, using the endpoint derivative
signs and exact interval transport above.  No handle, DET, or original-theorem
completion is claimed.
