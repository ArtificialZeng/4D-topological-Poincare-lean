# Explicit actual ambient crossing chart

`Poincare4D.KinkNormalCrossingChart.crossingChart s hs` is an actual smooth
partial diffeomorphism from `E2 x E2` to `E4`, for every nonzero real parameter
`s`. It is constructed from explicit inverse formulas, not an assumed normal
chart or a purely tangent-plane calculation.

Write `r2(x,y) = x^2+y^2` and `h(x,y) = sqrt(1-r2(x,y))`. Its strict open source
is `r2(u+v)<1`, and its strict open target is `x^2+y^2<1` in the first two
coordinates of four-space. Both contain the origin. The map is

`Psi(u,v) = (u+v, h(u+v)*(u0-v0), s*h(u+v)*(u1-v1))`.

On the target its inverse is explicitly

`u=((x+p/h)/2,(y+q/(s*h))/2)` and
`v=((x-p/h)/2,(y-q/(s*h))/2)`,

where `h=h(x,y)`. The strict target/source inequalities prove `h>0`;
consequently both `h` and `s*h` in the inverse are nonzero. The code proves
both inverse identities, preservation of both domains, openness, and
infinite differentiability of both directions on their respective domains.
These data are assembled into the actual reference `PartialDiffeomorph` API.

The actual hemisphere vectors are `(u0,u1,h(u))` and `(u0,u1,-h(u))`. They are
proved to lie on the actual unit two-sphere, to have smooth ambient coordinate
functions on the strict base disk, and to define continuous sphere-valued
maps. Their ranges are exactly the positive and negative open hemispheres.
`crossingMap_north_axis` and `crossingMap_south_axis` identify the two chart
axes exactly with the actual global polynomial core on these hemisphere
parameters. These are curved sphere branches, not their linearizations.

The final coverage statements ensure completeness of this local normal form.
Every global sphere point above the strict base disk has nonzero third
coordinate and belongs to one of the two actual hemisphere branches.
`core_image_in_target` proves the exact set identity

`range(core s) intersect target = Psi '' ((planeDomain x {0}) union ({0} x planeDomain))`.

Thus no additional global branch of the actual sphere core enters the target
cylinder. This set identity holds even for zero `s`; invertibility of the
ambient chart correctly continues to require `s != 0`.

Lean 4.35.0-rc3 builds the frozen 341-line module in 3398 jobs with zero
warnings. All 51 definition/theorem axiom checks report only `propext`,
`Classical.choice`, and `Quot.sound`. Commands and hashes are recorded in
`verification.json`.

The frozen source also passed an independent semantic review, direct source
Lean check, and fourteen independently selected key axiom checks. The report
is `research/kink-normal-chart-semantic-audit.md`; independent logs and
verification are in `research/kink_normal_chart_audit/`.

The conclusion is the actual ambient local crossing normal form. It does not
identify a global regular neighborhood with a four-dimensional kinky handle,
construct a framed attaching port, assign the oriented intersection sign, or
compare the global compact plumbing model with the singular core image.
