# Standalone R3b review note

The active freeze is [B2CStatementsR3b](r3b_reviewed/source/B2CStatementsR3b.lean)
and its [SHA-256 manifest](r3b_reviewed/STATEMENT_FREEZE_R3b.sha256).
It imports only `B2CStatementsR2` and defines the collar, banded state and
active-strip contracts directly. The reviewed declarations live in
`Poincare4D.B2S.StandaloneR3b`. The two older R3 files and the earlier R3b
file are retired from active dispatch. Their proof objects are reused
through record conversions that retain the actual state and field.
`B2CAuditR3b` checks the manifest, the byte-identical proof import, exact
theorem types, non-vacuity, and the transitive axiom closure.

## Active-window agreement and the four review checks

R3 fixed the strip field over the whole protected open set. R3b fixes it
on `closure D.N ∩ Z.carrier` during the closed window `[a,b]`. Strict
margins put that window inside the admissible middle band.

1. The side and end fibers remain in the actual fixed closure. The
   protected two-band counter-instance is still excluded.
2. Within the window, integral-curve uniqueness identifies the strip
   flow with the protected side fibers, including both window endpoints.
3. The admissible critical heights exclude the low-critical counterexample.
   Signed active-window control gives swept-defect clearance and cutoff
   germs for nonconnecting trajectories as well.
4. Frontier inclusion forces every active frontier point into that same
   fixed side. The room invariance proof works in either time direction.

## Witnesses and the H2 consumer

`exists_product_exercised_cancellationR3b` gives an actual product
`OneCrossing`, its two signed native sections, and cancellation of exactly
its two critical points. `exists_product_nonempty_active_sideR3b` separately
exercises the field match at height 1/2 in a protected tube over a spherical
ball. The tube is the nonempty protected `A.side` of the product.

The literal canonical `Qplus 0` has no `BoundaryData` by
`H2L.canonicalQ_no_boundaryData`. The corrected `jointLayoutFrom J` uses
`JointMarkSupply J` to supply the standalone bands from actual A3 data.
For intrinsic ordering, `B2CCanonicalIntrinsicEndSupplyR3b` asks only for
regular tangential height restrictions on active physical ends and the
reference tangency near the active protected part. Horizontal-only
physical ends discharge these tests. The other open input is
`B2CIntrinsicSeparationSupplyR3b`, the intrinsic general-position and
section-footprint producer.

`b2c_ambient_sigmaCompactR3b` uses `ChartedSpace.locallyCompactSpace`
and `sigmaCompactSpace_of_locallyCompact_secondCountable` on the native
cylinder, which inherits the second-countable topology of the base.
