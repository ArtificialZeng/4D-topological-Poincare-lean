# Exact remaining rounded-to-original comparison

This batch closes the actual normalized family field and constructs the compact
native suspension needed by reference Isotopy. It does NOT integrate that
suspension. No rounded-to-original-upper sublevel homeomorphism, critical-level
crossing, global product or original Poincare completion is claimed.

## Actual object now available

For the unchanged original W, native J, g and any constructed
`T : InteriorRounding U g f0 f1 D S a`, the proved producer
`exists_native_comparison_suspension` returns `C : ComparisonSuspension U T`
under the genuine original isolated-band and original two-end regularity
premises. Its working manifold is literally W x R, with model `J.prod R`.
`comparison_product_boundary` proves its boundary is exactly the union of the
original bottom and top, each crossed with R. No boundaryless-W instance occurs.

Put r(x)=roundedFunction (roundingChart D) T.q x, ε=T.q.ε, τ=T.q.τ and c=D's
original critical value. Then

```
F(x,s) = (1-s)*(r(x)-c) + s*(g(x)-c-ε)
∂s F   = g(x)-r(x)-ε
C.Z(x,s) = (C.χ(x,s) • ((g(x)-r(x)-ε) • C.normalized.V(x,s)),
            C.ρ(x,s) * temporalCutoff(s)).
```

Already PROVED: native joint smoothness; compact actual tsupport; tangency to
both original ends at every parameter; zero joint dF(C.Z) on the ENTIRE exact
strip |F|<=2τ, 0<=s<=1; 0<=time component<=1 everywhere; unit time component
on C.active x [0,1]; and spatial zero outside C.active and on the original
deep sublevel x [-1,2]. C.active is the exact compact projection of tsupport χ.
ρ=1 on C.active x [-1,2], and χ=1 on the strip. The normalized field is nonzero
on that strip, has rate -1 there and global spatial rate in [-1,0].

These are actual constructed field equations. They are not input certificates
for an unproved flow and do not assert that a trajectory travels from 0 to 1.

## First missing geometric theorem

For this actual C.Z, prove full-neighborhood uniform local integral curves on
native model `J.prod R`: around each p:W x R, an OPEN O in W x R containing p,
a positive common time T, and actual curves through all q in O, jointly
continuous (joint smoothness is optional) and satisfying the native ODE.
Prove preservation of the separate sets `range bottom x R` and
`range top x R`, including interior initial points near the boundary.

Frozen native005 `exists_capped_joint_integralCurves` and
`exists_capped_global_integralCurve` are for W with model J and a field taking
values in TangentSpace J. They do not accept C.Z on the different product
model. Their actual halfspace coordinates, smooth extension, tangency and
Euclidean uniqueness/confinement construction should be adapted to this
product. The additional real coordinate is horizontal; its native chart and
extension compatibility must actually be proved. Installing Boundaryless on
W or treating W x R as the old W would be invalid.

Once that local producer exists, frozen `NativeUniformTime` uses native
uniqueness for continuation and is model-general. Cover the exact compact
C.Z.tsupport, use stationary curves off support, and obtain completeness.
Frozen native006 `continuous_compact_solution_family` then supplies global
joint continuity from local joint continuity, the group law, compact support
and off-support stationarity. End invariance also needs the actual product
local uniqueness/confinement proof.

## Exact next transport proof after integration

Reference RegularLevel/Isotopy.lean:2820-2888 constructs precisely this type
of compact suspension; its 2889/2892 calls are the missing boundaryless-only
complete-flow/joint-dependence calls. With native replacements, build

```
Phi(x) = (flow C.Z (x,0)  1).1
Psi(y) = (flow C.Z (y,1) (-1)).1.
```

The remaining reference argument needs actual native uniqueness at its later
3101/3211 uses too. Prove time transport 0->1 on the active region using the
unit time component and invariance; outside it, use spatial stationarity.
The time component is NOT identically one on all W x R. Prove level/sign
control from zero strip rate and derive the two inverse laws using the genuine
flow law and those cases. Then obtain jointly continuous endpoint maps and
separate original end membership iff. Spatial stationarity on Deep x [-1,2]
will give fixed original deep points after the time-coordinate bounds have
been established, not by assuming the desired endpoint map is fixed.

The exact target is a homeomorphism
`{r <= c} ≃ₜ {g <= c+ε}`. The endpoint identities of F are already proved in
resume007. Compose it with T.attachment to realize the original upper
sublevel, and establish compatibility with the chosen regular-region
transports before asserting a full crossing.

## Unchanged broader limitations

The isolated-band conditions are conditional conclusions for the selected
interior critical point, not extra assumptions imposed on the original
all-witness supplier. Arbitrary equal critical values still require the actual
combined modification and simultaneous attaching quotient. Resume007's
simultaneous compact disjoint support geometry remains retained read-only.
Both end half-handle crossings remain separate obligations. The inherited
reference rounded attachment is Type-0; universe-polymorphic crossing is not
claimed. Compatible puncture smoothing c/hc remains the original genuine
explicit input. Full handle calculus/DET/S2 and Poincare remain incomplete.
