# Next target: double-image avoidance of an external surface

Read-only localization; no new Lean theorem or triple-free conclusion is claimed.
Both the Lean 4.35 Mathlib pin `56a005855ea17e0b0958f73ec801ae140b0a1679`
and latest checkout `fbc1661a327737928fe9d69b74f7deaa09eecfbc` contain the
following exact native API in
`Mathlib/Topology/MetricSpace/HausdorffDimension.lean`:

* line 607: `Differentiable.dense_compl_range_of_finrank_lt_finrank`;
* line 600: `DifferentiableOn.dense_compl_image_of_dimH_lt_finrank`;
* line 590: `Differentiable.dimH_range_le`;
* line 189: `dimH_iUnion` for countable unions.

Thus this step needs **no new Sard theorem and no Haar/volume conversion**.
The native import is `Mathlib.Topology.MetricSpace.HausdorffDimension`; the
complex specialization may also import `Mathlib.Analysis.Complex.Basic`.
The reference's `Analysis/Calculus/Sard.lean:82` lower-dimensional null-image
lemma and our `clean_arc_realization/TangentSweepAvoidance.lean:31` use a longer
Hausdorff-to-Haar route; importing their large closure is unnecessary here.

## Precise two-movable-branch local contract

Let `A := ℂ × ℂ` and `T : Set ((ℂ × ℂ) × ℂ)`. The next minimal consumer
can have the following contract (this is a proposed signature, not compiled
or declared as proved in this note):

```lean
(δ f : ℂ → A) (hδ : Differentiable ℝ δ) (hf : Differentiable ℝ f)
(ρ₀ ρ₁ : ℂ → ℝ)
(hplateau : ∀ p ∈ T,
  ρ₀ p.1.1 = 1 ∧ ρ₁ p.1.1 = 0 ∧
  ρ₀ p.1.2 = 0 ∧ ρ₁ p.1.2 = 1)
(η : ℝ) (hη : 0 < η) :
∃ v : A × A, ‖v‖ < η ∧
  (let g : ℂ → A := fun z ↦ δ z - ρ₀ z • v.1 - ρ₁ z • v.2
   ∀ p ∈ T, ¬ (g p.1.1 = g p.1.2 ∧ g p.1.1 = f p.2))
```

Use the actual map
`Ψ((z,w),u) = (δ z - f u, δ w - f u) : ℂ³ → A²`.
It is differentiable. `Module.finrank_prod` gives real dimensions `6 < 8`.
The native density theorem chooses `v` outside its entire range in the open
ball of radius `η`. On the four actual plateaus a triple is **equivalent** to
`Ψ p = v`. No compactness of `T`, derivative-transversality assumption, or
pre-existing triple avoidance is needed for this local contract. Smoothness,
compact support, and norm bounds of the cutoffs are needed later for the
actual globally smooth relative perturbation, not for this algebraic identity.

For `z₀ ≠ w₀` with both in the allowed open `U`, two independently supported
cutoffs can be constructed using
`RelativeWhitneyFilling.lean:19::exists_interior_cutoff`: first retain
`tsupport ρ₀ ⊆ U \ {w₀}`, then construct `ρ₁` inside
`U \ tsupport ρ₀`. This gives disjoint supports and the four cross-plateaus on
an actual open pair neighborhood. The existing one-cutoff proof at
`WhitneySelfPosition.lean:242–264` is the pattern, but its public statement
discards part of that stronger support information. Do not infer absence from
the topological support merely from a single zero value of the cutoff.

## Compact finite-region assembly and the diagonal

Start with the already constructed smooth immersed disk `d`. The native-based
`Applications.lean:25::exists_uniform_self_separation` supplies `r > 0` valid
for every sufficiently C1-close later map. Hence every distinct self-pair of
that same later map belongs to `r ≤ dist z w`; the diagonal is not handled by
simply deleting an open set from a compact pair set.

For actual ordinary-hit control the relevant compact triple region is typically
`z ∈ K`, `w ∈ S = closedBall 0 R`, `u ∈ Lᵢ`, `r ≤ dist z w`, **not only**
`z,w ∈ K`. Properness of `fᵢ` gives the same real capture used in
`SimultaneousWhitneyPosition.lean:155–176`:
`Lᵢ = fᵢ ⁻¹' cthickening 1 (d '' K)` is compact and contains every new external
parameter when the new map is value-close by less than 1 on `K`.

On regions where both source branches are movable, cover by the above two-cutoff
plateaus and use finite induction. Earlier avoidance on compact regions is an
open C0 condition; immersion, self-transversality and external transversality
are preserved by the available quantitative C1 thresholds. Those assembly
proofs are still unwritten. For simultaneous avoidance of finitely many bad
image sets, use `dimH_iUnion` plus `dense_compl_of_dimH_lt_finrank`, or a null-set
union argument: an arbitrary finite intersection of dense sets is **not**
automatically dense.

## Protected and mixed triples are the actual remaining geometry

The current `exists_relative_simultaneous_filling` assumptions at
`SimultaneousWhitneyPosition.lean:111–122` do **not** imply that every external
hit is an ordinary point of the disk image. Its `hprotected` controls only
self-pair transversality with both disk parameters outside `U`; it does not
control a fixed disk branch against `fᵢ`.

With both branches protected, any old triple is unchanged, so relative avoidance
requires it already to be absent. In the actual ordinary-hit target `z ∈ K ⊆ U`,
the more immediate obstruction is a mixed triple with `w ∉ U`. One cannot use
two independent translations there. The fixed branch may even coincide with
an open patch of `fᵢ`. In the linear illustration, moving `(z,0)` by `(a,b)`
still meets the common fixed/external plane `{0} × ℂ` at `z=a`, with second
coordinate `-b`, for every small translation. The current assumptions do not
exclude this configuration. Merely adding desired mixed-triple avoidance as a
new input would hide the gap.

The faithful next geometric obligation is to prove, from the actual Whitney
boundary/collar construction, that the fixed outside-`U` disk meets each
external surface only in the prescribed boundary arcs/corner data. If that
locus is genuinely parametrized by finitely many smooth one-dimensional arcs,
a moving two-dimensional sheet can avoid it by the analogous `3 < 4` native
image-dimension argument. This arc/collar description has **not** been derived
here. Alternatively, finite fixed external coincidences would permit finite
lower-dimensional avoidance, but that finiteness is not supplied by the current
hypotheses and is generally wrong along shared Whitney boundary arcs.

Therefore the two-movable-branch plateau theorem is a precise immediately
implementable next target. It alone does not close `hordinary`, the protected
mixed case, or the actual boundary-production theorem.
