# Positive-cone rectangle / ellipsoid gauge

Task CX-POSITIVE-CONE-GAUGE; Codex author verified, official Lean 4.35.0.

## Actual proved result

`Cone m` is the unchanged positive cone `EuclideanSpace ℝ (Fin m) × ℝ≥0`.
Its physical time coordinate is the real coercion of the second component.
No positive-dimension assumption is present; m=0 is covered.

For arbitrary r₀,h,r₁ > 0 the exact requested raw formula is implemented:

- q(w) = ‖v‖² + 2t;
- B(w) = max(‖v‖/r₀, sqrt(t/h));
- α(w) = r₁ B(w)/sqrt(q(w)) off the origin;
- λ(s,w) = (1-s) + s α(w);
- ψ(s,w) = (λv, λ²t).

At the origin α is defined as 1; ψ is therefore still exactly 0, as required.
The inverse uses λ(s,w)⁻¹ on the same anisotropic ray. These are explicit
constructions: neither the homeomorphism nor bounds nor continuity is an input.

`gaugeHomeomorph r₀ h r₁ hr₀ hh hr₁ s : Cone m ≃ₜ Cone m` has both directions
jointly continuous in `(s,w)`, starts at identity, and satisfies:

* `forward_one_mem_iff`: ψ(1,w) has q≤r₁² iff the ORIGINAL w satisfies
  ‖v‖≤r₀ and t≤h;
* `gaugeHomeomorph_one_image`: the whole original rectangle maps exactly onto
  that whole half ellipsoid;
* `forward_boundary_iff`: physical t=0 is preserved in both directions;
* `forward_preserves_rays`: ψ commutes with `(v,t)↦(a v,a²t)` for every a>0;
* `forward_zero`: the origin is fixed at every time.

## Proof and the origin

Energy and gauge are homogeneous under the original anisotropic dilations.
This proves α, and hence λ, is constant on each nonzero ray, so reciprocal
scaling gives both exact inverses. The energy-one section is compact and
nonempty even for m=0 (the point (0,1/2) lies in it). The extrema of the positive
continuous gauge on that section give global positive lower and upper bounds
for α, and then bounds uniform in s for λ and λ⁻¹. The two coordinate maps at
the origin follow by squeeze; away from the origin they follow directly from
the explicit square-root and quotient formulas. No discontinuous α-at-zero
claim is made.

## Exact consumer and remaining work

The actual lower-normal collar producer uses the same positive block and
physical inward time, after retaining the original negative direction and
lower depth. This result supplies its unrestricted ray comparison.

**This raw family is not compactly supported.** It does not by itself extend by
identity outside the original native chart. A distinct compactified radial
collar producer is required before finite chart patching; the other assigned
worker owns the one-dimensional compact collar map. This module does not prove
that producer, finite end crossing, full handle cancellation, DET or the
original Poincaré theorem.

## Reproduction

`python3 compile.py PositiveConeGauge GaugeCompactBounds GaugeContinuity GaugeEndpoints ConeGaugeHomeomorph Audit`

All five actual proof modules have actual successful source-hash-matched build
receipts and no warnings. `Audit.lean` enumerates all 80 declarations owned by
these modules, including generated/private declarations, and checks their
transitive axioms. It rejects unsafe, partial, implementedBy, owned axioms and
any axiom beyond propext / Classical.choice / Quot.sound. Exact output is in
`all-owned-axioms.txt`; `verification.json` identifies all accepted source hashes.
No dependency library was rebuilt or changed. Failed exploratory receipts and
`development/GaugeChecks.lean` are preserved, excluded from the accepted proof
closure. The proof is an elementary explicit construction built from the
imported Mathlib norm, square-root and compactness theorems, with no additional
external mathematical theorem or unpublished premise.
