# Constructed boundary-tangent transport of an original family

This batch belongs to `Poincare4D.ProperCappedTangentTransport`.
The three new sources are frozen in `source-freeze.json`, with dependency order in
`source-order.json`. No accepted source, canonical file, or reference file was edited.

## Actual terminal and original hypotheses

`HalfspaceLevelTransport.exists_halfspace_level_transport` is, in the namespace
above, `exists_halfspace_level_transport F hF hK O hO hKO hinterior hboundary`.
Its ambient spatial space is `Space := ℝ × (Fin 4 → ℝ)` and its state space is
`State := ℝ × ((Fin 4 → ℝ) × ℝ)`. Normal coordinate is first; family time is last.

`F : State → ℝ` is globally smooth. Define:

* `zeroCylinder F = {p | 0 ≤ p.1 ∧ F p = 0 ∧ p.2.2 ∈ Icc 0 1}`;
* `activeZeroCylinder F = zeroCylinder F ∩ tsupport (timeCoefficient F)`.

Only the latter set is required compact. Thus a time-independent region may
have a noncompact zero level. `O` is an arbitrary prescribed open neighborhood
of this compact set. At every active zero point of positive normal coordinate,
the ACTUAL full spatial differential `spaceD F p` is nonzero. At every active
zero point of normal coordinate zero, the ACTUAL horizontal differential
`boundaryD F p` is nonzero. These are hypotheses on the original function,
not on a caller-supplied field, flow, sublevel equivalence, or transport certificate.

The terminal constructs `H : Space ≃ₜ Space`, smooth in both directions, with:

* `0 ≤ (H x).1 ↔ 0 ≤ x.1` and `(H x).1 = 0 ↔ x.1 = 0`;
* for EVERY `x` in the halfspace,
  `F (atTime (H x) 1) = 0 ↔ F (atTime x 0) = 0`, and
  `F (atTime (H x) 1) ≤ 0 ↔ F (atTime x 0) ≤ 0`;
* an ACTUAL compact spatial `C ⊆ spacePart '' O`, such that both `H` and
  `H.symm` are identity outside `C`, and both `tsupport (H-id)` and
  `tsupport (H.symm-id)` are contained in `C`.

Because `H` is onto and preserves the halfspace in both directions, the stated
pointwise iff is an equivalence of the ENTIRE original halfspace sublevel sets,
not only a chosen handle image or a modified-function sublevel.

## Construction actually proved

1. `TangentFamilyField.lean` uses coordinate derivatives of `F`. Its weighted
   gradient has normal component `normal² * ∂normal F` and horizontal components
   `∂i F`. The positive denominator is
   `(normal * ∂normal F)² + Σi (∂i F)²`. The stated interior/boundary regularity
   proves this denominator positive on the compact set. A genuine smooth bump
   equal to one near that set and supported in `O` produces a globally smooth
   compactly supported correction `V`; it is tangent to the ENTIRE normal-zero
   hyperplane. It is also zero wherever the actual family derivative is zero.
2. `HalfspaceFamilyTransport.lean` integrates the actual suspension `(V,1)`.
   The referenced completeness theorem applies to this field as a compact
   perturbation of the constant vertical field. The genuine integral curve has
   exact parameter `time + t`. Hyperplane invariance is proved by ODE uniqueness;
   it is not postulated. The full derivative of `F` vanishes on an open set
   containing the compact set and the complement of the time-derivative support.
3. `HalfspaceLevelTransport.lean` proves that along a real trajectory the zero
   set in `[0,1]` is closed AND open: every zero lies in the cancellation open
   set, where the actual derivative vanishes. Connectedness gives zero
   persistence; intermediate value gives sign persistence. Actual group laws
   give the two-sided inverse. For spatial points outside the projected field
   support, the explicitly fixed spatial/vertical-time curve is an integral
   curve; uniqueness proves that both spatial maps are identity there. This
   supplies the compact support needed for subsequent chart gluing.

The proof never substitutes a normal-square map as a diffeomorphism.

## Exact reused versus fresh prerequisites

`InvariantHyperplane.lean` is an unchanged, 105-line reference source. It was
read in full and freshly rebuilt in this gate, together with all five public
statements. Its SHA is in `reference-freeze.json`. It proves the zero/positive/
nonnegative/negative/nonpositive normal-coordinate invariance from actual ODE
uniqueness and intermediate value.

All other actual import objects are read-only cache reuse, individually
matched to the accepted independent `proper_morse_slab_crossing_peer_review`
closure and hash-frozen before and after. The necessary reference namespace is
resolved by a complete selected-module symlink farm; no reference proof body
was altered. The only newly built reference object is explicitly distinguished.
`evidence/cache-provenance.json`, `resolved-header-sources.json` and the
before/after hashes record the actual closure. Development target objects are
excluded from the fresh gate. This is an author gate, not an independent review.

## What is NOT yet constructed on the same actual W

This batch is a genuine Euclidean halfspace producer, not a completed actual
capped-W slab crossing. Pullback/gluing still requires all of the following to
be constructed from the SAME accepted `W`, original `g`, common levels and
chosen critical neighborhoods:

* smooth ambient representatives of the native chart family near the relevant
  compact blocks, with the actual compact active-zero set contained there;
* verified spatial regularity of that family on the whole remaining interior
  transition region, and verified horizontal regularity on both native ends;
* support neighborhoods whose spatial projections lie in the actual chart
  source, followed by compatible finite-chart pasting;
* the complete original-sublevel comparison after the prescribed interior and
  boundary handles are removed/inserted, including every cutoff transition and
  every point outside support.

In particular the raw boundary regularity hypothesis is NOT available at a
boundary critical point. Such points must be handled by the accepted full
physical half-handle crossing, and the leftover transition regularity must be
proved, not assumed to follow from a chosen handle's containment. No
`Boundaryless W`, whole-slab equivalence, product, or Poincaré conclusion is
claimed.
