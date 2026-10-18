# Exact original-function crossing contracts and the boundary gap

This audit concerns the specified intermediate Lean interfaces, not the published four-dimensional theorem. Reference and frozen sources remain unchanged.

## 1. Unit descent on a strip containing a critical point is impossible

`stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Attachment/ManifoldHandle.lean:2828`, `morse_smooth_handle_attachment`, assumes smooth compactly supported v, completeness, and

`∀x∈f ⁻¹' Icc (c−ε) (c+δ), fromTangentSpace (f x) (mfderiv I Ireal f x (v x)) = −1`.

At an actual critical point p with f(p)=c, ε>0 and δ>0, the left side is zero. Consequently this contract cannot be supplied by the actual critical Morse data. Its name cannot be taken as a theorem automatically realizing a critical crossing. Its proved conclusions are mainly the local handle and its flow collar, under the stated premises. `CriticalDescentObstruction.no_unit_descent_at_critical` and `no_strip_unit_descent_of_critical` formally prove precisely this obstruction, without completeness or auxiliary smoothness assumptions.

## 2. The real original-function transport candidate

`.../Morse/Attachment/ManifoldHandle.lean:17604`, `morseSublevelIsotopyFamily`, is the explicit family

`F_s(x)=(1−s)*(morseRoundedFunction(x)−c)+s*(f(x)−c−ε)`.

At s=0 its zero-sublevel is the rounded-function sublevel; at s=1 it is the ORIGINAL f-sublevel at c+ε (`morseSublevelIsotopyFamily_sublevel_zero/one`, lines18462/18471). This is a legitimate route to the original function, unlike merely renaming the rounded target.

`no_critical_morseSublevelIsotopyFamily_strip` at line18150 proves full strip regularity from actual unique-critical data on an enclosing f-band, explicit positive ε/δ/r and radial cutoff bounds. These numerical inequalities and uniqueness must be produced. Multiple equal critical values require the corresponding finite disjoint construction; no distinct-values condition was previously proved.

`.../Morse/RegularLevel/Isotopy.lean:2571`, `exists_relDiffeomorph_sublevel_of_regularFamily`, can then construct smooth reciprocal sublevel maps from a jointly smooth F, a compact whole parameter strip, whole-strip noncriticality, and a closed fixed set separated from the strip with unchanged signs. Crucially it assumes `[I.Boundaryless]`, as does `.../RegularLevel/NoCriticalValues.lean:18` (`no_critical_value_transport`). The latter actually constructs a complete compactly supported field and diffeomorphism from compactness and no critical points; it is not necessary to input an unexplained flow when its full hypotheses hold.

The actual native capped W has boundary. Its missing top face is removed, but the entire bottom and cap-top remain native boundary (`CappedBoundary.boundary_eq_ends`). Neither a Type* compatibility edit nor passing to its interior justifies using these boundaryless whole-strip theorems: the relevant compact original band can meet both ends.

`.../Morse/RelativeHandleAttachment.lean:194` gives a genuine handle-adjunction homeomorphism on a specified set, after explicit radius choices, but its target is still the rounded-function sublevel. It does not by itself bridge to the original f.

## 3. Boundary critical points cannot be ignored

The existing g has nonzero NATIVE full derivative near both ends because of its nonzero inward slope. Nevertheless its restrictions f₀ and f₁ themselves are Morse functions and may have critical points between adjacent common regular levels. Common regularity only excludes critical points AT the two endpoint levels.

For a concrete mathematical specification test, take R⁴×[0,1] with g(x,t)=‖x‖²+t+2. Its full native derivative is never zero (vertical derivative 1). Both a=1 and b=5/2 are regular for g and both end restrictions: the bottom restriction is ‖x‖²+2, top is ‖x‖²+3. The bottom value b occurs at nonzero x, so its derivative is nonzero. Yet the a-sublevel is empty while the b-sublevel contains (0,0). Zero interior handles cannot identify these sublevels. This elementary model is recorded as a mathematical interface counterexample, not claimed as a newly formalized Lean counterexample or a counterexample to the original theorem.

The next actual whole-slab construction must therefore handle the finite interior critical points AND both full end restrictions' finite critical points. Boundary-tangent pseudo-gradient transport on the complement of the chosen local models, with actual completeness/preservation, is still needed. The current batch supplies those end models with the correct original g, rather than adding impossible unit-descent data.

## 4. Boundary-related names are not automatically native boundary consumers

`.../Morse/BoundaryHandle.lean` begins with `[I.Boundaryless]` and constructs a cocore/attaching collar in an interior Morse chart. `.../Morse/BoundaryChart.lean:105` is useful for a half-space SET D in an ambient smooth chart to an open Euclidean set, with an explicit whole-set formula. A native boundary-point open neighborhood of W is not itself diffeomorphic to an open Euclidean neighborhood. To use that theorem for actual W, an explicit local extension/doubling chart and exact D=half-space equation must be constructed; its chart cannot be presumed. This is separate from the present actual inward half-handles.
