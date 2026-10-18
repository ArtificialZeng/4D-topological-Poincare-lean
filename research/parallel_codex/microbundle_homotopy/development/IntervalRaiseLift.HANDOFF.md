# Supported interval-raise lift

Source: `IntervalRaiseLift.lean` (frozen SHA256 `f8f56f46d701876872a232701d3753b6fe011b6fbdb5410af3fa057b45136419`).

Public API, namespace `PunctureSmoothing.Microbundle`:

- `intervalRaise lam : C(A × unitInterval, A × unitInterval)` is literally `(a,t) ↦ (a,max t (lam a))`.
- `exists_intervalRaise_lift ξ lam V hsupp ht` constructs a `BundleMapRepresentative ξ ξ (intervalRaise lam)` and proves that it fixes every source point whose base height is at least `lam` at that base point.

The only geometric input `ht` is actual triviality of the pullback to `V × unitInterval` along `intervalNeighbourhoodInclusion V`; `hsupp` places the closed support of the real-valued `lam` in `V`. No global lift or openness of a closed restriction is an input.

Proof: the two closed base sets are `C0 = {(a,t) | lam a ≤ t}` and `C1 = Prod.fst ⁻¹' tsupport (fun a => (lam a : ℝ))`. They cover the entire base because `lam a = 0` off the support. The second restriction is factored through `V × unitInterval` by an actual continuous subtype map and the genuine pullback-composition germ equivalence. The accepted closed-cover lift-and-paste producer then constructs the representative, with exact identity on `C0` in its source. In particular, points over bases outside the support are fixed.

Official 4.35 development compile: session 49533 DONE0, zero diagnostics; normal object `objects/IntervalRaiseLift.olean`.

Own-source fresh/all-declaration gate and exact reused prerequisite hashes: `development/IntervalRaiseLift.author-verification.json`. It excludes the entire shared normal objects directory from the search path and links only named prerequisite objects into its own prefix. Other same-batch prerequisites and old canonical/reference/package caches are reused; the root whole-batch acceptance gate remains separate.

This producer is directly consumed by the root's locally finite ordered composition for Milnor 6.9. By itself it does not assert interval-retraction lifting, homotopy invariance, or contractible-base triviality.
