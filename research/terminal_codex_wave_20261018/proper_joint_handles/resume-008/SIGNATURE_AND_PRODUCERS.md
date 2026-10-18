# Exact resume008 contract and producers

The actual consumer is the comparison missing from resume007: for an existing
`T : InteriorRounding U g f0 f1 D (protectedEnds U F) a`, construct a homeomorphism
from `{roundedFunction (roundingChart D) T.q <= c}` onto the ORIGINAL
`{g <= c+T.q.ε}`, preserving the separate bottom/top membership and fixing
`{g <= c-T.q.ε-(T.q.r^2+T.q.δ)/2}`. Composing with T.attachment gives the actual
original upper-sublevel handle realization. No transport/homeomorphism is an input.

## Bounded first geometric producer

For the literal family `F(x,s)=comparisonFamily (roundingChart D) T.q s x`,
construct `V : (x:W) -> R -> TangentSpace J x` with joint native smooth section,
compact exact support in W x R, `d_x F_s(V_s)=-1` on the ENTIRE exact compact
thin strip, global scalar rate in [-1,0], and `d height(V_s)=0` at BOTH ends
for every parameter. Also construct the corrected spatial transport field
`(∂_s F) V`, rather than assuming it. The terminal must feed the compact
suspension in reference Isotopy: `(χs*w, ρ*χt)`; `(w,1)` is not compactly supported.

Hypotheses: the unchanged original native smooth g, f0, f1, compact exhaustion;
original isolated-band noncriticality except the selected actual D.p; original
f0/f1 band regularity; and the already CONSTRUCTED T. These regularity hypotheses
remain conditional for one selected critical point, and do not exclude shared
critical values from the original all-witness supplier.

Named data supplier: `exists_actual_joint_handles_and_native_rounded_attachments`
(resume007/ActualNativeRoundedAttachments.lean), retaining the entire original
h,p,c,hc,U,W,g,f0,f1,K,ell,D,R,S tuple and all controls. T is supplied by
`exists_joint_interior_rounding`; its native_family_smooth, compact_family_strip,
native_family_regular, end_family_regular, bottom_value/top_value and product_germs
are proved outputs. T.rounded_nonempty is witnessed by the image of the zero
standard handle under T.attachment; no empty target or empty critical stratum
is postulated. c/hc is still the original compatible puncture smoothing premise.

## Source-backed construction and model discipline

* Frozen resume003 `exists_bottom_local_field` / `exists_top_local_field` build
  actual horizontal local fields from original product germs and end regularity.
  Adding a parameter-dependent spatial constant leaves these rates unchanged.
* `exists_interior_coordinates` constructs a genuine partial diffeomorphism
  from an open subset of native W to an open Euclidean target, only at an
  interior point. `exists_unitSpeedVectorField_on_directional_chart` constructs
  actual local fields. Apply this on its product with R using direction (v,0),
  and PROVE zero time component from the coordinate formula.
* Work on W x R with model J.prod R when gluing: vector fields there with proved
  zero time component represent families of spatial fields. Partition of unity
  preserves BOTH the time-component equation and original boundary tangency.
  This does not install a boundaryless atlas on W or W x R.
* Reference RegularLevel/Isotopy.lean:1703 assumes Boundaryless and cannot be
  instantiated at W. Its partition argument is reusable after actual native
  local fields are supplied. At 2820-2888 the reference proves compact support
  for a cut-off suspension; at 2889/2892 its two flow calls assume Boundaryless.
  Native resume005 gives actual capped-W local/completed flows, but the product
  model is different. A genuine product halfspace local-flow argument remains
  necessary before that transport can be claimed.

Prior files and evidence remain frozen. Author results only, no independent
PASS or Poincare/critical-crossing completion claim. Universe Type-0 restriction
of the inherited rounded attachment consumer remains explicit.

## Implemented terminal and exact next input

`exists_native_comparison_family_field` now CONSTRUCTS the full native family.
`exists_native_comparison_suspension` CONSTRUCTS `ComparisonSuspension U T`,
including the actual formula

```
Z(x,s) = (χ(x,s) * (g(x)-rounded(x)-ε) • V(x,s),
          ρ(x,s) * temporalCutoff(s)).
```

`temporalCutoff(s)=smoothTransition(2-s)*smoothTransition(s+1)`;
`A=fst '' tsupport χ` is compact; ρ=1 on A×[-1,2]; χ=1 on the exact strip;
χ vanishes on Deep×[-1,2]. The proof computes the actual parameter derivative
`g-rounded-ε` and proves dF(Z)=0 on the strip, rather than assuming level
preservation. `comparison_product_boundary` proves the exact boundary of
native W×R is (bottom(W) union top(W))×R. Only R is boundaryless.

`exists_actual_joint_handles_and_native_comparison_suspensions` consumes the
previous all-witness theorem ONCE and retains every old witness/control,
adding `HasJointComparisonSuspensions`. Every actual original rounded T can
be used, conditional only on the honest original isolated-band/end-regularity
premises. The active-region and deep stationarity equations are field facts,
not yet trajectory or endpoint-map facts.

The terminal input still missing from the composition is a proved uniform
local solution family for this actual Z on native model J.prod R, with full
(W×R)-open initial-point neighborhoods and end preservation. Native005's
`exists_capped_joint_integralCurves` has model J on W, not J.prod R on W×R.
Its local chart/extension proof must really be adapted to the product
halfspace. Generic native uniqueness/uniform-time continuation and native006
compact-flow continuity can then be reused. No such flow is assumed here.
