# Original Casson seam junctions: bounded source-level guidance

Scope: frozen `Poincare4D.ThreeStageSmoothAtlas.seamAtlasTarget`, its two original parameter junctions, and existing direct coordinate suppliers. This is mathematical/source guidance, **not a new Lean proof, build, or acceptance of the unfinished atlas**. No author source was changed. The existing Claude author remains the sole atlas writer.

## Finding: the frozen target does not require a smooth original τ-parametrization

`SeamTarget.lean:166–188` asks, for the original `T`, depth-one `v`, and original `ThreeStageLowSpineComplement T`, for an open `W` containing the original parent/child interiors and all interior corrected seam points; an existential native `ChartedSpace (EuclideanHalfSpace 4) W`; `IsManifold (𝓡∂ 4) ∞`; every point interior; and the exact marked parent chart

```
(((c.toPartialEquiv p : W) : ThreeStageLowSpineComplement T) : BlockUnion T)
  = innerOpenPoint T v j (annulusMark p hp)
```

on the whole prescribed `annulus (collarWidth / 2)`.

The target does **not** mention τ, does not assert `ContDiff` of the original attaching map in a preassigned boundary smooth structure, and does not demand extension of a specified earlier atlas. Consequently, failure of the original τ-parametrization to be C¹ in old coordinates is **not a contradiction to this target**. It forbids a particular unsmoothed coordinate construction, not smoothing of this topological adjunction.

There is a real additional obligation for the author's existing incremental approach: `localArcAtlasTarget` (`LocalArcCrossingAtlasTarget.lean:62–129`) retains exact outside crossing charts, parent/child CP3 charts, exact local crossing charts, and the marked annulus in ONE atlas. New junction charts must have genuinely smooth overlaps with those exact charts. The docstring explicitly excludes both junctions (`:27`). The weaker final target cannot be cited as proof that this stronger compatibility obligation is automatic. Conversely, there is no need to add an unsolicited raw-τ smoothness requirement to the frozen final target.

## Checked original speed jump at 0≡1

Use the local real lift `x=τ` for the local branch and `x=τ−1` for the outside branch. Let `R=portRadius=1/4`, `r=normalRadius=1/8`, `gap=R−r=1/8`, and keep the original transverse `(u,v)`.

* `BoundaryPeriodicLocal.lean:100–138,287–288` gives the local longitudinal input `lineMap leftParameter rightParameter (2τ)` and its exact left-port coordinates. Near the left port, the PL functions are on fixed affine/constant branches (the actual transverse radius is <1/16, whereas gap=1/8).
* For `negative=false`, local base radius is exactly `R−4·gap·x = R−x/2`, and the two angles at the boundary are `π/2+u/2` and `π/2−u/2+v`.
* For `negative=true`, local base radius is instead `R−(2π+4·gap)·x = R−(2π+1/2)·x` near this port. Thus **1/2 is not the local speed for both signs**.
* `BoundaryPeriodicOutside.lean:24–30,60–93` gives the outside point at `t=−2x`. Direct differentiation gives `∂t gamma(0,u)=3R·direction(u)`. Hence its base radial speed with respect to x is `−6R=−3/2`. At `u=0`, this is also immediate from `gamma_core_im(t)=R+3R·t(1−t)` and `gamma_core_re(t)=1−2·smoothstep(t)`.
* `BoundaryPeriodicFamily.lean:54` has `normalAngle` through `smoothstep`, whose derivative is zero at both endpoints. The phase first jets therefore do not repair the radial speed jump.

This is a valid obstruction to claiming the literal concatenated curve is C¹ in an unchanged parent boundary coordinate. Both one-sided radial derivatives have the **same sign**; there is no fold forced by the speed mismatch. These are direct algebraic calculations from the pinned formulas, not newly compiled Lean declarations.

The τ=1/2 endpoint must be read through the **right port map**, including `signedSwap`/`planeTwist` for the sign. Do not copy the left-port calculation without that transformation. `coordinates_right` and `portMap_portMap` are the existing exact suppliers.

## Reuse the actual common port coordinates

`KinkCharts.lean:83–121` already identifies the SAME `diskChart` with the outside inclusion on one side and the closed local realization on the other, including equality at the base port circle. `patchCoord`/`portMap` handle the right-side swap; `diskChart_localChart`, `plumbing_overlap`, and `contDiff_plumbSwap`/`contDiff_plumbSwapInv` (`:400–558`) supply actual native transitions.

Use this port coordinate for the parent **at positive inward depth**. It crosses the base port circle and so avoids trying to use `outsideChart` beyond its source. Caution: `diskSource` requires the normal coordinate to have norm <r. The seam itself has normal norm r and is not a point of that CP3 chart. At depth zero use the original closed-port relation/coherence and the original quotient topology; do not silently put the boundary point in `diskSource`.

Existing local collar `collarReal` (`HalfCollarTarget.lean:66–99`) is a regularization at positive depth with the exact original boundary at depth zero. Its local inverses and `argAt` (`:103–127`) should be reused. A windowed argument is also necessary for the child inverse across 0≡1 or 1/2; using the previously one-sided principal argument verbatim creates a branch-cut problem. `eArg x` and its integer correction power themselves remain periodic and smooth.

## Concrete scalar junction rounding with a checked rank estimate

This is a **construction template for the missing geometric proof**, not a claim that the actual full collar has already been constructed.

In common left-port polar coordinates, the original inward collar first jets have base radial displacement

* outside: `−μ x`, μ=3/2;
* local: `−λ x−d`, λ=1/2 or 2π+1/2;

and normal radial displacement `−d` on both sides. The local `−d` is visible in BOTH `collarRadius1` and `collarRadius2` (`HalfCollarTarget.lean:89–92`); forgetting it is another false matching condition.

Choose a smooth nondecreasing step H with H=0 on (−∞,−1], H=1 on [1,∞), H(−s)=1−H(s), and 0≤H≤1. For example, the usual `exp(−1/t)` step has these properties; their Lean proofs/supplier are an obligation, not assumed here. Set F(s)=∫ from −1 to s of H. Then F=0 for s≤−1, F=s for s≥1, and F′=H. For d>0 define

```
S(x,d) = −μ*x + (μ−λ)*d*F(x/d) − d*H(x/d).
```

It agrees EXACTLY with `−μ x` when x≤−d and with `−λ x−d` when x≥d, and extends continuously at d=0 to the correct piecewise linear radial parameter. Its actual derivative is

```
∂x S = −μ + (μ−λ)*H(x/d) − H′(x/d)
      ≤ −min(λ,μ) < 0.
```

Thus `(x,d) ↦ (S(x,d),−d)` has nonzero Jacobian for every d>0. This is a useful verified monotonicity mechanism even for λ>μ (negative plumbing sign); it does not rely on a small slope mismatch. A scaled wedge can be used with the corresponding scaling in F and H.

The actual old collars are **not equal to this first-order model**: outside gamma is curved; the local collar has sqrt corrections; the phases depend on depth/transverse data. The remaining real step is to express both in the same original port polar coordinates, retain their exact original boundary values, and prove uniform first-derivative control for the nonlinear correction on a sufficiently small original neighborhood. One then needs an actual inverse/injectivity proof and original quotient openness. Do not freeze a theorem that assumes those finished charts or a ready smooth boundary collar as input. The estimate above is only the scalar part of that proof.

## Preserve smooth overlaps; avoid a new C∞ gap

A bare replacement of |x| by sqrt(x²+d²) is smooth for d>0 and has the right d=0 limit, but those two facts do **not** prove compatibility with the existing exact crossing charts. If the child-side transition is identity while the parent-side transition differs by a nonzero O(d²) term, the joined transition may be C¹ but not C².

For the author's exact-chart route, the clearest sufficient condition is: the new parent formula equals the appropriate OLD FULL collar map when `|x|≥C*d`, not merely its first jet. At every nonjunction seam point x≠0 there is then a neighborhood on which the old/new crossing chart transition is literally identity; away from the seam use the existing native CP3 smooth transitions and the new positive-depth inverse. A proof that the transition difference is flat to all orders would also work, but finite-order matching is insufficient.

Choose one common local junction formula and restrict it to small transverse neighborhoods, rather than independently choosing unrelated formulas for each ζ-centre: overlaps of two new junction charts then have a direct exact coordinate comparison. Preserve the child `childCoord` formula and original seam labels; verify the shifted real lifts differ by one at 0≡1 and use the integer correction power's periodicity.

For atlas assembly use the already-existing `LocalFamily` (`LocalAtlas.lean:37–47`): it only asks `ContDiffOn` on the **actual** overlap domain, with exact coordinate comparison. Its `lIsManifold` and `lChartDiffeo` discharge the native atlas bookkeeping. There is no need to manufacture globally smooth extensions of transition functions outside their overlaps.

## Precise current boundary of evidence

| Claim/interface | Finding |
|---|---|
| Frozen seamAtlasTarget requires τ smooth at the junction | FALSE: no such clause in its exact type |
| Original positive-sign raw τ has a speed jump at 0≡1 | YES by pinned formulas; local 1/2 versus outside 3/2 |
| This speed jump prevents the original topological quotient from admitting the target atlas | NOT ESTABLISHED, and does not follow |
| Existing actual common parent port coordinates | Present, via diskChart/port coherence and affine swap transitions |
| Scalar depth-dependent smoothing with nonzero Jacobian | Explicit analytic model above; not Lean-compiled in this note |
| Full original four-dimensional junction chart, inverse, original quotient openness, and all exact overlap transitions | STILL A REAL AUTHOR OBLIGATION |
| seamAtlasTarget / original Casson standardness / full Freedman theorem | Not proved by this note |

No new axiom, sorry, strengthened success premise, alternative quotient, or changed original marked annulus is proposed. This note gives a bounded continuation for the existing writer and does not change any project completion percentage.
