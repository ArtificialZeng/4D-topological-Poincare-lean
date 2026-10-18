# Focused BoundaryData consumer contract audit

Read-only theorem-contract audit, 2026-10-17. No Lean source, configuration,
or frozen file was changed, and no new kernel verification is claimed here.

## Verdict

The proposed assembly can construct every field of
`FiniteWhitneyCancellation.BoundaryData (range f) g` and immediately consume
`BoundaryData.exists_move`. It need not assume the desired collar or its
stationary membership equation. No extra avoidance condition on the original
continuous filling outside the closed half-disk is necessary.

One source-domain condition must be explicit: the actual moving source chart
`b` must satisfy `∀ t ∈ Icc (-1) 1, (t : ℂ) ∈ b.target`. A formula
`χ w = g (b.symm w)` merely for `w ∈ b.target` does not imply this condition.
Without it, that chart may be centered somewhere else and cannot parametrize
the required whole model patch. The open-interval shared-curve hypotheses and
the open neighborhood equality `d = σ` are also essential as stated below.

This is a genuine conditional geometric consumer of the existing bands, not
an unconditional construction from arbitrary original Whitney boundary data.
The raw clean tangent, paired gauge, source-parameter, and full stationary
fiber hypotheses remain actual geometric inputs.

## Sets and the necessary uniform selection

Use unambiguous names:

* `H = {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ z.im}`;
* `H° = {z : ℂ | ‖z‖ < 1 ∧ 0 < z.im}`;
* `Γ = ofReal '' Icc (-1) 1 ∪ UpperArc.circle '' Icc (-1) 1`;
* `Uₘ, Vₛ, F` are the actual returned four-dimensional band domains/map;
* `B : Set ℂ` is the newly selected open base neighborhood;
* `A = Subtype.val ⁻¹' B : Set (BoundaryWhitneyMove.Base η)` is the
  `BoundaryData.U` field. It is not either four-dimensional band domain.

The parameterized upper semicircle really is all of the upper unit circle.
For `‖z‖ = 1` and `0 ≤ z.im`, the inverse parameter is
`t = z.re / (1 + z.im)`, lies in `[-1,1]`, and satisfies `circle t = z`.
The current `UpperArcCoordinates` gives the forward norm and parameter
identities but does not name this full range equality. It is a small actual
algebraic proof obligation, not an additional geometric assumption. It gives
`H \ Γ ⊆ H°` without requiring a separate abstract frontier theorem.

Since `Γ × {0}` is compact and contained in the open `Uₘ ∪ Vₛ`, and the
original filling equals `σ` on open `J ⊇ Γ`, choose `B ⊆ J` and a positive
normal margin first. They can satisfy a stronger closed product containment
if useful. Then choose one sufficiently small `η > 0` so that:

1. `B × ball 0 (2*η) ⊆ Uₘ ∪ Vₛ`;
2. `Base η \ B ⊆ H°` (coercing base points to `ℂ`);
3. every physical moving point `((t : ℂ),(u : ℂ))` with
   `|t| < 1+η`, `|u| < η` belongs to **`Uₘ`**, not just its union with `Vₛ`;
4. `Rη = {w | |w.re| < 1+η ∧ |w.im| < η} ⊆ b.target`;
5. `Ioo (-(1+η)) (1+η) ⊆ Jₘ`, the real open shared-curve interval.

All five requirements follow from compact-open margins and remain valid
after shrinking `η`. Requirements 3–5 use the compact diameter zero section
or compact real axis interval; they do not follow from requirement 1 alone.

For requirement 2, an explicit compactness proof avoids any unsupported
statement about an infinitesimal outer strip. With `B` fixed, take
`K = closedBall 0 2 ∩ (H°)ᶜ ∩ Bᶜ`. On this compact set the continuous function
`φ(z) = max (‖z‖ - 1) (-z.im)` is strictly positive: otherwise `z ∈ H`, and
`z ∉ H°` forces `z ∈ Γ ⊆ B`. If `K` is nonempty, take its positive minimum
and choose `η ≤ 1` below it; if it is empty, only the first bound is needed.
For a point of `Base η`, both entries of this maximum are at most `η`.
This proves requirement 2. Consequently every added lower/outward base point
is in `B ⊆ J`; it is not necessary to assume that `d` avoids `range f` there.

## Every BoundaryData field

Retain all raw hypotheses of
`ActualBoundaryBands.exists_actual_boundary_band_map`, with its `δ` renamed
`σ`. In particular, retain the actual stationary source chart `a`, its whole
central fibers for all stationary source points, closedness of `f`, the open
stationary interval `Jₛ` beyond both ends, the diameter avoidance hypothesis,
both clean three-column conditions, and the two actual positive covector
inequalities. Do not replace those covector inequalities by an unproved
verbal claim about opposite signs.

| BoundaryData field | Actual construction / proof |
| --- | --- |
| `η`, `positive` | The simultaneous positive choice above. |
| `U`, `open_U` | `A = val ⁻¹' B`, relatively open in `Base η`. |
| `contains_boundary` | A point outside `A` lies in `H°`; neither `normSq = 1` nor `im = 0` is possible there. This also covers the short lower-circle and extended-diameter tails in the actual model. |
| `disk` | The original continuous `d` restricted to `Base η`, not `σ` substituted over the disk interior. |
| `collar` | Restrict the existing continuous band map `F` along `(p,z) ↦ (p.val.val,z.val)`. Product containment makes this defined on all `A × ball 0 (2η)`. No ambient embedding or framing extension across the disk is needed. |
| `zero` | On `A`, `d = σ` because `B ⊆ J`; the actual band zero formula gives `F(p,0) = σ p`. Equality only on `Γ` would not suffice for this field. |
| `stationary` | The existing **whole range** equation for `F` is exactly `normSq p = 1 ∧ z.re = 0`, hence the required `fixedArc η` equation. No new stationary membership hypothesis is introduced. |
| `interior` | Outside `A`, the base point lies in `H°`, where the original `d` is assumed to avoid `range f` over the entire stationary source. This is not merely avoidance of a chosen stationary parameter patch. |
| `patch` | The actual formula `j y = b.symm ⟨y.val 0, y.val 2⟩`. |
| `open_patch` | The model patch is an open rectangle in its two free coordinates; restrict the real-linear coordinate homeomorphism to `Rη`, then compose with the genuine inverse chart on `b.target` and the open source inclusion. The total function `b.symm` is not itself a global homeomorphism. |
| `moving` | The entire physical moving rectangle lies in `Uₘ`, so use the actual moving-plane formula for `F`. The shared real-axis equality then cancels its two base terms, and the whole `b.target` parameter formula identifies it with `g ∘ j`. |

The coordinate order in `patch` is important. In `SingularWhitneyMove.Patch`,
the first and third real coordinates are free; coordinates 1 and 3 are zero.
Thus its base/normal pair is `((t : ℂ),(u : ℂ))`, while its source-chart read
is `t + u*I`. Reading coordinates 0 and 1 would collapse the patch.

For every model patch point the last field reduces explicitly to

```
F ((t : ℂ),(u : ℂ))
  = σ (t : ℂ) + χ ⟨t,u⟩ - χ (t : ℂ)
  = χ ⟨t,u⟩
  = g (b.symm ⟨t,u⟩).
```

The equality `χ(t) = σ(t)` must hold on an open real interval `Jₘ`
containing `[-1,1]`. The actual model has `|t| < 1+η`; equality only on the
closed diameter cannot justify this formula on its whole source patch.
Likewise, `Jₛ` in the stationary input must be open beyond both ends:
`Base η` contains short lower semicircle continuations near the corners.

## Minimal extra entry data and terminal scope

Besides the existing raw band inputs, the consumer needs only:

```
[T2Space X]
(g : C(X, FourSpace))
(b : actual PartialDiffeomorph from X to ℂ)
(moving_target : ∀ t ∈ Icc (-1) 1, (t : ℂ) ∈ b.target)
(moving_formula : ∀ w ∈ b.target, χ w = g (b.symm w))
(Jₘ : Set ℝ) (open_Jₘ : IsOpen Jₘ)
(axis_in_Jₘ : Icc (-1) 1 ⊆ Jₘ)
(moving_shared : ∀ t ∈ Jₘ, χ (t : ℂ) = σ (t : ℂ))
(d : C(ℂ, FourSpace))
(J : Set ℂ) (open_J : IsOpen J) (boundary_in_J : Γ ⊆ J)
(boundary_germ : EqOn d σ J)
(cleared_interior : ∀ z, ‖z‖ < 1 → 0 < z.im → d z ∉ range f)
```

Neither `B`, `η`, the collar, its range-recognition equation, nor containment
of the complete model patch should appear among the inputs: they are derived
by the uniform selection and field construction above. A strongest useful
consumer can keep the constructed `j` formula, construct `BoundaryData`
internally, and return `exists_move` with its literal conclusion
`G (1,x) ∈ range f ↔ x ∉ range j ∧ g x ∈ range f`.

This last equation removes every intersection of the moving source **inside
that entire patch**, and preserves all moving-source intersections outside
it. It does not by itself say that exactly two global moving-source
preimages existed. If that stronger application is wanted, the input pairing
data must still account for remote moving preimages; no closedness assumption
on `g` is needed just to construct BoundaryData or perform its source-local
continuous move. The stationary remote sheets are already handled by the
actual closed-map/full-fiber proof in `ActualBoundaryBands`.

The remaining implementation obligations are the elementary upper-circle
surjectivity, simultaneous compact-open selection, and the exact model patch
coordinate embedding. The raw geometric boundary-germ inputs themselves are
not derived by this audit. No counterexample or hidden contradiction to the
stated complete contract was found.

## Read scope / snapshots

Read the full BoundaryData contract and its immediate consumer, the actual
band assembly and cleaning proofs, moving-plane formulas, upper-arc
coordinates, and the referenced model domain/patch definitions. Important
source SHA256 values at this audit:

* `ActualBoundaryBands.lean`: `e5cc42f50844b781ff8b27dea6db570108d7ef57f9fdf6fc493d88469a156764`.
* `CleanOpenBandMap.lean`: `bbb904394b794dddd57e3e5a2ad2784e35b7d0cd329e16b895b1dddbd93836fc`.
* `UpperArcCoordinates.lean`: `9be6d3bf6b3e3bf34c8d70b97305f84451d6ffdee39f477f3f2307c510d62216`.
* `BoundaryWhitneyMove.lean`: `58ce4aaee38866a7aca2b109ae6627dfe1f2311776fd51e52beb6d0093c55ce2`.
* `FiniteWhitneyCancellation.lean`: `eaf0a0b064e937dc6594424010fdeac94e8a88e5b3f14412f1188e650608044f`.
* `SingularWhitneyMove.lean`: `5882c3f223776f36697507547ee16477ca49415cb2935cc4c31e628b6cbc6b25`.
