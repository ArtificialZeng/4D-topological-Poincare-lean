# Actual cut-tube/co-core seam: bounded coordinate audit

This is a read-only geometric audit, authored by `supported_avoidance` after canonical461 passed. No Lean proof source, reference, configuration, or frozen batch was changed. The formulas below distinguish existing checked lemmas from calculations still requiring a new formal source. No new kernel-certified theorem is claimed by this report.

## 1. Objects and already proved contracts

Write `R = GlobalSelfPlumbing.portRadius = 1/4`, `r = normalRadius = 1/8`, `δ = ExplicitPeriodicTube.radius negative > 0`. All transverse parameters below are the original **complex** `w = u + i v`, with `‖w‖ ≤ δ`; neither component is set to zero. From `radius_lt_width`, `width = min(gap/2)(outsideWidth/2)` and `gap = R-r`, one has `δ < 1/16`.

| Checked source and location | Actual contract used |
| --- | --- |
| `CutGeneratorPieces.lean:33–37,78–84` | `firstTime a=(1-a)/2`, `lastTime a=1-a/2`; first/last outside pieces lie in the corresponding actual cut half. |
| `CutGeneratorPath.lean:44` and `CutGeneratorFold.lean:12,54` | Four equal quarter-arcs of `cutFamily`. First/last quarter identities are currently **private** lemmas: a new consumer must unfold `Path.trans` or prove its own exported identities. |
| `CutGeneratorTube.lean:15,30,35,130` | Literal full complex parameter restriction; exact endpoint co-core disks and exact whole tube/co-core intersection. |
| `GeneratorCocore.lean:73,82,150,156` | Endpoint disk: height `A(u)=7/16*cos(u/2)-u/4`, normal `r*exp(i*(π/2+v))`, for every closed-disk parameter. |
| `HalfOutsideCollar.lean:117–145` | Inverse retains whole normal disk; actual radial direction and actual roof-time formulas, not an arbitrary collar. |
| `CutParentCross.lean:91` and `ExtendedCrossArms.lean:18,35` | Half-collar time `h` becomes physical long coordinate of length `L=R*(1+3h)`; right arm uses the actual `signedSwap negative`. |
| `CutTubeBoundary.lean:112,121` | Entire tube lies on the same S³; its sphere point is the normalized physical extended-cross point. |
| `CocoreHemisphereChart.lean:86,99,125,152` | Genuine whole `ℝ×ℂ` hemisphere chart, explicit inverse after undoing signedSwap; entire co-core is exactly `[-3,3]×closedDisk r`. |
| `CocoreAttachmentHeight.lean:17–33` | The actual `A` is smooth and `A'(u)=-7/32*sin(u/2)-1/4 ≤ -1/32`, globally. |
| `SphereCutTube.lean:34,41,48` | Same-sphere endpoints and no additional intersection with either whole co-core. |

The chart is the same one used to locate the complete actual co-core, not a newly chosen comparison homeomorphism.

## 2. Exact near-end times and both signed formulas

Let `T` denote the original `sphereTube` unit-interval parameter. Let `b=false` be its left endpoint and `b=true` its right endpoint. Put

```
τ = T                 (b=false),       τ = 1-T             (b=true),
s = 1/2-2τ,
c = if b then 1 else -1,     ε = if negative then -1 else 1.
```

For `0≤τ≤1/4`, the outside-family time is `s` on the left and `1-s` on the right. This follows from the **two** nested `Path.trans` rescalings, not from the old quarter-path time itself. Set

```
X = Re(gamma(s,u)),       Y = Im(gamma(s,u)),
a = 1-X,                 ρ = sqrt(a²+Y²),
Θ = 1-2*smoothstep(s) = 6τ-32τ³.
```

`BoundaryPeriodicOutside.gamma_reflect` gives the right base as `-conj(gamma(s,u))`. Consequently, on both sides the actual vector `base-center b` is

`c*a + i*Y`.

The original normal is, without changing either transverse parameter,

`N_b = r * exp(i*ν_b)`, where `ν_b = π/2 + c*ε*Θ*u/2 + v`.

The case `b=true` must first undo **the same actual** `signedSwap negative` in the hemisphere inverse. Applying it only to the base or silently dropping its conjugation is incorrect. Once it is undone on both physical coordinates, the formula above has no additional conjugation of `N_b`.

## 3. The missing roof germ and the actual hemisphere reading

Assume near the seam that `a>0`, `ρ>R`, and `|Y/a|<3`. The ray from the port center reaches the cut plane inside the radius-3 outer circle; hence its first roof is the cut plane. The required new, presently unexported roof identity is

`roof b (R/ρ * (c*a+i*Y)) = ρ/(R*a)`.

It follows from the existing `HalfRoofGeometry.ray_mem_shiftedHalf_iff`: the proposed cut point is `i*(Y/a)` and belongs to the literal convex half-disk, while every larger ray parameter violates its real half-plane condition. This does **not** require differentiability of a convex gauge.

Substituting the checked inverse collar formula then gives

```
h = (ρ/R-1)/(ρ/(R*a)-1) = a*(ρ-R)/(ρ-R*a),
L = R*(1+3h) = 1 - (1-R)*ρ*X/(ρ-R*a).
```

The actual sphere tube, read in `CocoreSphereChart.chart negative b`, must therefore satisfy the following new exact identity on this near-end domain:

```
(chartHomeomorph negative b).symm (sphereTube negative (T,w))
    = (Y/a, (r/L) * exp(i*ν_b)).
```

The common normalization of the physical pair cancels from the inverse ratios. At `τ=0`, `X=0`, `Y=A(u)`, `h=1`, `L=1`, and this is **exactly** `(A(u), r*exp(i*(π/2+v)))`, the checked co-core disk formula. For `τ>0` sufficiently small, `X>0`, `L<1`, and the normal norm is **strictly larger** than `r`. It is not permissible to replace this normal radius by the endpoint value `r`.

A convenient explicit common box for all original closed-disk parameters is `|τ|<1/64`, `|u|<1/16`, with arbitrary `v`. Direct bounds give `|X|≤33/256`, `a≥223/256`, `|Y|≤29/64`, `|Y/a|≤116/223<3`, `ρ>R`, and `L>R`. These are derived bounds, **not yet Lean lemmas**. They leave room beyond the whole original closed disk since `δ<1/16`.

## 4. Concrete extension across the endpoint and its inverse

The preceding right-hand side defines an actual candidate ambient map for **negative as well as positive** `τ`:

`Φ_b(τ,u,v) = chart negative b (Y/a, (r/L)*exp(i*ν_b))`.

For `τ<0` the actual half-outside coordinate is no longer applicable, but this formula still defines a point in the already proved full hemisphere chart. In that direction `X<0`, `L>1`, and `‖normal‖<r`, so the extension lies on the co-core **inside** side, with height strictly between `-3` and `3`. For `τ≥0` the required equality with the original tube uses the roof germ above; it cannot be inferred just from equality at `τ=0`.

One explicit inverse strategy, avoiding a global invertibility claim about the gauge, starts from hemisphere coordinates `(y,W)` near the endpoint. Set

```
H = ‖W‖,       L = r/H,       D = sqrt(1+y²),
ρ = R + ((L-R)/(1-R))*(D-R),
ξ = (1-ρ/D) + i*(ρ*y/D).
```

A local inverse of `(s,u)↦gamma(s,u)` at `(1/2,u₀)` recovers `s,u` from `ξ`; then `τ=(1/2-s)/2`. A short phase argument for `W/H` recovers `ν_b`, after which `v=ν_b-π/2-c*ε*Θ*u/2`. `BoundaryPhaseCoordinates.phaseWindowHomeomorph` supplies the actual short-argument homeomorphism.

The existing `BoundaryPeriodicOutsideInverse.planarLocalChart` proves this only at `(s,0)`. It does **not** already provide it at every `(1/2,u₀)` of the original closed transverse disk. That additional full-face derivative calculation is necessary.

## 5. Nonzero derivatives on the entire endpoint face

Expanding the checked literal gamma formula gives

```
X = τ*(6-9/4*sin(u/2)) + τ³*(-32+20*sin(u/2)),
Y = (7/16-3τ²)*cos(u/2)-u/4+8uτ²-64uτ⁴.
```

Thus, at `τ=0`, for **all** real `u,v`,

```
x₁ = X_τ = 6-9/4*sin(u/2) ∈ [15/4,33/4],
Y_τ = 0,    Y_u = A'(u),    ρ₀=sqrt(1+A(u)²),
q = ∂τ(r/L) = r*(1-R)*ρ₀/(ρ₀-R)*x₁ > 0.
```

The derivative of `(τ,u,v)↦(height,normal-radius,normal-angle)` has rows

`(A(u)*x₁, A'(u),0)`, `(q,0,0)`, `(3*c*ε*u,0,1)`.

The real Cartesian determinant of the full hemisphere reading is therefore

`-r*A'(u)*q > 0`.

For example `45/128 ≤ q ≤ 33/32`, so this determinant is at least `45/32768`. These calculations give an explicit nondegenerate inverse-function route on the **whole endpoint face**, including `‖w‖=δ` and both signs. They do not assert a preferred framing or an ambient intersection invariant. `algebra-check.json` records symbolic checks of the expansions and rational identities; these are not substituted for Lean proofs.

## 6. Minimal next formal batch and actual union boundary

The shortest batch should prove, in this order:

1. The cut-plane roof identity on its exact open conditions, and public first/last-quarter readings with all complex parameters.
2. The actual hemisphere-reading identity and the analytic `Φ_b` extension across `τ=0`.
3. At every `(0,u₀,v₀)` with `u₀²+v₀²≤δ²`, the full derivative above and an actual open source chart from the inverse function theorem. No inverse-germ equality or local flatness is an input.
4. A neighborhood excludes the opposite foot and far portions of this closed embedded tube, using compactness and the checked exact endpoint intersections. In the produced source coordinates the **whole actual union** must then have membership
   `{τ≤0} ∪ {τ≥0 and u²+v²≤δ²}`.

Interior points of the endpoint disk have a neighborhood entirely in that union. At its parameter-circle edge, use a genuine short polar chart for `(u,v)` and `κ=δ-sqrt(u²+v²)`. The local union becomes `{τ≤0 or κ≥0}`. This corner can be straightened by the explicit whole-plane homeomorphism

`(τ,κ) ↦ (x=τ+κ, z=max(-τ,κ))`,

whose inverse is `κ=z-max(-x,0)`, `τ=x-κ`. Its second coordinate is nonnegative **exactly** on that union. This is a linear change followed by a continuous max-shear, of the same elementary type as the already checked `BoundaryPortFlowbox.cornerHomeomorph`; it is not yet an exported theorem for this seam.

Items 1–4 and the actual whole-union membership are missing Lean consumers, even though the relevant coordinate formulas and positive margins are explicit. They must not be replaced by an intrinsic `JoiningSpace ≃ D3` argument. After those proofs, they would establish the required local ambient half-space model at the attaching edge; simultaneous global marked-pair standardness or a Kirby-zero comparison remains a separate task.
