# Exact regular-transport contract

This batch supplies the boundary-compatible **regular** transport part of the original capped slab problem. It does not cross any critical handle.

## Native space and formulas

`W = ProperCobordism.CappedCylinder (U : Set P)` is the literal open subset
`{(p,t) : P × unitInterval | t < 1 ∨ p ∈ U}` with the inherited native product-with-boundary atlas `CappedBoundary.cappedChartedSpace U`.

The actual end flow is produced on boundaryless P (never on an assumed-boundaryless W). Given a positive normal width d, put

`χ_d(t) = 1 - Real.smoothTransition ((t-d)/d)`.

It equals 1 for t≤d and 0 for t≥2d. The constructed native diffeomorphism is

`Φ_s(p,t) = (curveAt v complete p (s * χ_d(t)), t)`.

This preserves height literally. At t=1 the cutoff vanishes, so cap membership and the entire top are preserved pointwise. Inverse time and the reference actual flow addition law prove both inverse identities. Smoothness is proved by composing the genuine joint smooth end flow with the native Icc height map, and by the open-subtype smoothness equivalence. It does not infer an open Euclidean atlas for W near its boundary.

## Actual reference producers consumed

The read-only reference paths below are under `stable435/differential-geometry/DifferentialGeometry/`.

* `Topology/Morse/RegularLevel/VectorField.lean:522`, `exists_unitSpeedVectorField_on_strip`: from actual smooth f and a compact strip with no critical points, construct a smooth compactly supported end vector field, derivative exactly −1 on that strip and globally between −1 and 0.
* `Analysis/ODE/Flow/CompactSupport.lean:184`, `exists_globalIntegralCurve_of_compactSupport`: constructs the complete flow, rather than accepting completeness as an input.
* Same file, `contMDiff_curveAt`, `curveAt_add`, `curveAt_zero`, `curveAt_injective`, and `curveAt_eq_self_of_not_mem_tsupport`: genuine smoothness, group and support facts.
* `Topology/Morse/RegularLevel/Flow.lean:421`, `sublevel_transport_of_stripUnitSpeedVectorField`: complete image equality of the **original f** sublevels, using only strip-unit derivative and global rate bounds. Applied for every shifted threshold pair a−t,b−t with the same vector field.

The nearby `unitSpeedFlowOfVectorField` requires derivative −1 globally and is **not** used for this compactly supported strip field. The stronger existence theorem `no_critical_value_transport` is imported for its established closure, but the new proof directly consumes the field/completeness/strip-transport producers so that the same flow works for all t.

## Exact original-g image equality

For an actual proper g:W→ℝ whose already established open bottom neighborhood N satisfies `g(p,t)=f(p)+t`, the second source produces δ>0 and one native W diffeomorphism H such that

`H '' {z | height z ≤ δ ∧ g z ≤ a} = {z | height z ≤ δ ∧ g z ≤ b}`.

H fixes the entire upper half (height≥1/2), as well as the whole top, and preserves every height everywhere.

The proof does not assume all of the thin collar lies in N. It first constructs the compact end-flow support K and the compact base projection L of the actual band `g⁻¹([a,b])`. Compactness gives a uniform bottom collar only over K∪L. K is invariant under H because H fixes all points with base outside K and is injective. On K both source and image therefore satisfy the original product formula. Outside K, H is the identity; a point with original g-value in (a,b] would lie over L and the product formula would put its end value in the regular strip, which is contained in K. This contradiction proves reverse coverage for all outside points.

## Still missing for the full slab

The hypothesis that `[a-e,b]` has no critical point of the **end restriction f** is explicit. Adjacent common regular levels only exclude critical points at the levels; they do not imply this whole end-band condition. Accordingly this batch cannot be applied across boundary Morse critical levels without the previously built boundary half-handles and their missing global crossing/gluing argument.

No whole original W slab attachment, upper-sublevel/handle union identification, rounded-function substitution, W boundaryless instance, impossible descent field at an actual critical point, global product, or recognition theorem is asserted. An eventual complete proof must assemble the regular transport with the three strata of actual critical data and then prove the whole original upper-sublevel equality.

One additional exact boundary for downstream use: the second theorem proves original-g transport only in its returned thin collar. It does not claim monotonicity of g at intermediate heights in the horizontal cutoff transition zone. The first flow's compact end support is chosen before the uniform original-g germ radius is selected. A later global gluing consumer must either reselect the same end field's height cutoff after that radius, or separately control the transition zone; the present theorem is not such a global gradient-like flow certificate.
