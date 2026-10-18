# Relative uniform self-separation with protected corners

The minimal safe interface uses a **compact regular buffer**, not just
derivative control on an arbitrary compact source. The resulting theorem has
one common `ε > 0` and one common `r > 0` before quantifying over every allowed
perturbation. No perturbed-map global injectivity or finite self-intersection
conclusion is an input.

## Necessary domain distinction

For arbitrary compact `S`, derivative closeness only at points of `S` is
insufficient, even if old and new maps are globally smooth. Take
`S = {0} ∪ {1/n : n ≥ 1}` in `ℝ`, and `f = id`. A smooth plateau bump around
one isolated `1/n`, avoiding all the other points of `S`, can move its value
to `1/(n+1)` while keeping derivative exactly one on every point of `S`.
For each such perturbation the bump support is away from zero, so smoothness
at zero is preserved. These collisions become arbitrarily close as `n`
increases; even their value errors tend to zero. Thus uniform control on
`Df|S` alone cannot yield a radius valid for all perturbations.

There are two valid repairs: convexity of `S`, or derivative control on an
ambient regular buffer. The adopted interface chooses the latter, retaining
arbitrary compact `S`. For the actual closed-disk consumer a convex-source
version would also be possible, but is not a second implementation target.

## Adopted single-theorem contract

Implemented name:
`IsCompact.exists_pos_self_separation_of_eqOn_protected` in
`research/mathlib_foundations/RelativeSelfSeparation.lean`.

`E` is finite-dimensional real normed; `F` is any real normed target, without
finite-dimensionality or completeness assumptions. Inputs are:

* compact source `S`, compact regular buffer `K`, and open fixed region `P`;
* actual geometric coverage `S ⊆ P ∪ interior K`;
* the **old** map `f` is locally injective relative to `S` at every point of
  `S ∩ P`;
* `fderiv ℝ f` is continuous on `K` and injective there.

Output:

```lean
∃ ε > 0, ∃ r > 0, ∀ g : E → F,
  EqOn g f (S ∩ P) →
  (∀ z ∈ K, DifferentiableAt ℝ g z) →
  (∀ z ∈ K, ‖fderiv ℝ g z - fderiv ℝ f z‖ < ε) →
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → g x = g y → r ≤ dist x y
```

There is no derivative condition at a protected corner outside `K`, and no
value-closeness condition is needed for this separation theorem. Exact
agreement is required on the entire fixed neighborhood intersected with `S`,
not merely at its corner points. Finiteness of the corner set is not needed
by the analytic theorem; it is useful when the geometric consumer constructs
`P` and `K`.

## Proof route and exact reuse

1. At each protected point, intersect an old locally injective open patch with
   `P`. Every admissible `g` has the same values on its intersection with `S`,
   so its injectivity follows directly from the old patch.
2. At each remaining point of `S`, coverage places it in `interior K`. Choose
   a positive-radius closed convex ball lying in `K`. Apply the existing
   `CompactImmersion.lean:115`
   `IsCompact.exists_pos_norm_sub_le_of_injective` to that ball. Shrink its
   open central ball so all pairs lie within the estimate's radius. This is a
   quantitative injective patch for **all** sufficiently derivative-close
   `g`, using no segment outside `K`.
3. Select finitely many of these fixed open patches with native
   `IsCompact.elim_finite_subcover`
   (`Mathlib/Topology/Compactness/Compact.lean:208`), and take a positive
   minimum of their derivative tolerances.
4. Apply native `lebesgue_number_lemma_of_metric`
   (`Mathlib/Topology/MetricSpace/Pseudo/Lemmas.lean:120`) to this fixed cover.
   Its radius is chosen before `g`, so it is uniform over the entire allowed
   family. Two closer source points belong to one injective patch.

Calling the existing
`CompactSelfIntersections.lean:24::exists_pos_self_separation_of_locally_injOn`
separately for each `g` would only produce `∀g,∃r`; it would not establish this
stronger `∃r,∀g` contract. The proof must use the common finite patch cover.

## Actual cutoff consumer and remaining geometry

For finitely many corners `A`, the geometric caller should supply an open
fixed neighborhood `P` where the old filling is locally injective. If the
old map is `C¹` immersed away from `A`, the compact set `S \ P` is disjoint
from `A`. A sufficiently small compact thickening of `S \ P` avoids `A` and
can be used as `K`; its interior contains the remaining source points. The
actual derivative-control domain must include this thickening.

`DoubleCutoffPerturbation.lean:46` already proves exact fixed germs away from
the two topological supports. Its value/derivative estimates at lines 80–129
show the correct algebraic perturbation shape. The current statements require
global smoothness of the old map; they are **not** already a piecewise-corner
consumer. For the new use, supports must avoid a whole neighborhood of `A`;
the same derivative formula and compact cutoff derivative bounds are applied
only on `K`. This gives exact agreement on `S ∩ P` and small derivatives on
the whole buffer, including every transition region.

After this separation step, all distinct self-pairs lie in the actual compact
off-diagonal region `{(x,y) ∈ S×S | r ≤ dist x y}`. General-position arguments
still need to establish derivative transversality there, including any
protected/protected pairs. The proposed theorem does not construct Whitney
corner data, smooth a corner, exclude triples, or prove finite self-pairs by
itself.

## Implementation status

The single theorem is now implemented in `RelativeSelfSeparation.lean`, frozen
at SHA-256
`c29fb307a97e49f5d8ea7749cc5c801c2811fd5fc07ffc908fb82b6ed33653e1`.
Author run 43478 completed fresh full-source compilation of the unchanged
`CompactImmersion` prerequisite and the new source, plus the sole public
axiom/type query, on both Lean 4.35 and 4.36. Both pass with empty source logs
and only the standard three axioms. Exact counts and evidence are in
`../mathlib_foundations/RELATIVE_SELF_SEPARATION_REPORT.md`.
The isolated-source example above remains a mathematical diagnostic, not a
separate formalized Lean counterexample. No actual Whitney-corner consumer is
claimed here.
