# Explicit outside family with a proved uniform transverse domain

Frozen source: `formal435/Poincare4D/BoundaryPeriodicOutside.lean`.

SHA-256: `c332c0db35101dd7ef5056c6e5347739e7d181a1bb7e36eeea4be59daf504341`.
400 lines; 49 public declarations. No old frozen source, aggregate, or
existing aggregate axiom audit was modified.

## Actual formula and port faces

Set `R=1/4`, `h=t(1-t)`, `F=3t²-2t³`. The actual complex plane map is

```
Re gamma(t,u) = (1-2t) [1+2h-(R+5Rh) sin(u/2)]
Im gamma(t,u) = (R+3Rh) cos(u/2)-4u h².
```

`continuous_gamma` and `contDiff_gamma` prove continuity and real C∞
regularity on the whole real parameter plane.

`gamma_eq_bezier` proves that this is precisely the cubic Bezier curve
whose four controls are

```
1  + R  i exp(iu/2),   1  + 2R i exp(iu/2),
-1 + 2R i exp(-iu/2),  -1 + R  i exp(-iu/2),
```

followed by the explicit correction `-4iu t²(1-t)²`. Thus the correction
vanishes to second order in longitudinal time at both ends. `gamma_zero`
and `gamma_one` prove the complete moving port-face formulas for every real
`u`; neither endpoint equality specializes to transverse parameter zero.

## Uniform actual membership, including both endpoints

`exists_uniform_strip` proves a positive common width for every
`t` in the closed interval `[0,1]`, with actual membership in the holed
`GlobalSelfPlumbing.outsideBase` and strict outer bound `norm gamma < 3`.
The proof does not accept uniform membership as an input.

For `t<=1/2`, the real part is nonnegative for every real `u`. Indeed the
factor in brackets is at least `3/4+3h/4`, using `sin<=1` and `h>=0`.
Hence the distance to the other hole centered at `-1` is at least 1.

Let `e(u)=i exp(iu/2)` be the actual unit radial direction of the port at
`+1`. The radial projection of `gamma-1` satisfies the exact identity

```
Re[(gamma(t,u)-1) conj(e(u))] = R+t a(t,u),
```

where `a=outwardCoefficient` is an explicit continuous polynomial/trig
expression and `a(t,0)=3R(1-t)`. On the compact half interval `[0,1/2]`
this coefficient is positive. A proved compact tube argument produces a
single positive transverse width on which `a>0` and `norm gamma<3`.
Since the unit-direction projection is at most the actual norm, the own
hole distance is at least `R`, strictly greater when `t>0`.

The exact reflection formula `gamma(1-t,u)=-conj(gamma(t,u))` treats the
other half and swaps the two actual holes. This includes endpoint
equalities correctly, with closed rather than strict own-hole distance.

The final joint consumer API is

```
exists_uniform_strip_strict :
  ∃ δ > 0,
    (∀ t ∈ Icc (0:ℝ) 1, ∀ u, |u| < δ →
      gamma t u ∈ outsideBase ∧ norm (gamma t u) < 3) ∧
    (∀ t ∈ Ioo (0:ℝ) 1, ∀ u, |u| < δ →
      gamma t u ∈ BoundaryOutsideFlowbox.baseSet)
```

The same chosen width satisfies both clauses. The strict clause uses the
positive factor `t*a`, and its reflection near the other endpoint.

## Embedded core and actual transverse jets

The center arc has real coordinate `1-2F(t)` and imaginary coordinate
`R+3Rt(1-t)`. The smoothstep polynomial has derivative `6t(1-t)` and is
strictly increasing on the closed interval. This proves `injective_core`;
continuity and compactness give `isClosedEmbedding_core` for the actual
complex center arc.

The four `HasDerivAt` theorems prove these actual derivatives at `(t,0)`:

```
x_t = -12h                     y_t = 3R(1-2t)
x_u = -(1-2t)(R+5Rh)/2          y_u = -4h².
```

`coreJacobian` is defined as their two-by-two determinant.
`coreJacobian_eq` and `coreJacobian_pos` prove

```
det = 48h³+(3R²/2)(1-2t)²(1+5h) > 0    (0<=t<=1).
```

At both endpoints the second summand is strictly positive. At every
interior time the first summand is strictly positive. The quartic
correction is therefore essential at the midpoint, where the uncorrected
symmetric Bezier family has zero transverse derivative.

## Verification and limits

- Lean 4.35.0-rc3 target build: exit 0, 3435 jobs, no warnings (`build.log`).
- Fresh direct source elaboration: exit 0, empty `direct-source.log`.
- All 49 public declarations: independent `#print axioms` source in
  `AxiomAudit.lean`; exit 0, only `propext`, `Classical.choice`, and
  `Quot.sound` (`axioms.log`, `declarations.json`).
- Frozen source and three key frozen dependencies have matching before
  and after SHA-256 snapshots.

This module proves a concrete family, actual uniform domains, center arc
embedding, and nondegenerate actual center jets. It does not yet prove
that the entire parameter strip is an embedding, construct an inverse
function chart, assemble a periodic solid torus, identify return
transport, or fix an attaching framing. Those statements are not hidden
in any definition field or additional input.
