# Proper immersions: finite double values in a compact target

Status: final author PASS on Lean 4.35.0 and 4.36.0-rc1. Independent review has
not been claimed. No umbrella, existing checker, README, configuration,
canonical, reference, or previously frozen proof source was changed.

## Exact public result

`ProperSelfIntersections.lean` has one public theorem:
`IsProperMap.finite_doubleValues_of_injective_fderiv_difference`.
Final SHA256:
`29637136bd75c38bbfbab162eb0d5d968f9efad9f86fef424b2e6e3899be367d`.

Let `E` be a finite-dimensional real normed space and `F` any real normed
space. Assume `f : E → F` is proper and `C¹`, every `Df x` is injective, and
the actual derivative of `(x,z) ↦ f x - f z` is injective at every distinct
coincident source pair. For every compact `C : Set F`, put

```
D = {y | y ∈ C ∧ ∃ x z, x ≠ z ∧ f x = y ∧ f z = y}.
```

Then `D.Finite`, and for every source point `x` with `f x ∈ C \ D`, every
source point `z` satisfying `f z = f x` equals `x`. The latter quantifier is
over the entire source, with no second-source compact restriction. It does
not assert uniqueness of fibres over values outside `C`.

Neither finite-dimensionality nor completeness of `F` is assumed. The result
also handles empty compact sets and more-than-two-point fibres: the finite
image construction does not count ordered pairs as distinct target values.

## Proof, reuse, and duplicate check

The proof is a direct consumer of existing interfaces:

1. `IsProperMap.isCompact_preimage` makes `f ⁻¹' C` compact and captures every
   source point mapping into `C`.
2. `IsCompact.finite_selfPairs_of_injective_fderiv_difference` from the frozen
   `CompactSelfIntersections.lean` makes the distinct coincident source pairs
   in that full inverse image finite.
3. Their image under `p ↦ f p.1` is proved equal to the literal set `D` above.
   A non-unique fibre over a value in `C` would contradict avoidance of `D`.

The existing foundation modules and Mathlib `Topology`/`Analysis` were searched
for proper self-intersection, finite self-pair, and double-image interfaces.
The compact-source theorem above was present; no proper compact-target wrapper
with this whole-source fibre conclusion was found. The only imports of the new
module are `CompactSelfIntersections` and
`Mathlib.Topology.Maps.Proper.Basic`. No new compactness or local-injectivity
argument was introduced.

This is an ordinary reusable finiteness lemma. It does not construct a generic
immersion, clear a Whitney disk, or prove a disk embedding theorem.

## Checks

`verify_proper_self_intersections.py` freshly compiles both prerequisite
sources (`FiniteRegularFiber`, `CompactSelfIntersections`) and the complete new
source in each toolchain. It then checks the sole new public theorem. Both
versions passed with zero source diagnostics and only `propext`,
`Classical.choice`, and `Quot.sound`. Forbidden-token and special-option counts
are zero; all nine explicitly tracked source/configuration/evidence hashes
remain unchanged in each run. Normal Mathlib dependency caches are reused;
this is not a full dependency-closure rebuild or hash claim.

* 4.35.0 / Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`:
  `proper-self-intersections-435/verification.json`.
* 4.36.0-rc1 / Mathlib `fbc1661a327737928fe9d69b74f7deaa09eecfbc`:
  `proper-self-intersections-436/verification.json`.

The frozen manifest is `ProperSelfIntersections-freeze.json`. Fresh objects are
under each evidence directory's `objects/`; the ordinary same-directory object
is the successful 4.35 direct build.
