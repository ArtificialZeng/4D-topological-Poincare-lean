# H1 tube shrinking and adaptation

Authority is Claude. Scope is this directory. The frozen targets are T3 and T4 in
`HA2Statements`. T1, T2a and T2b are inputs. The original topological Poincare
theorem remains incomplete. No mixed site exists by `HandleSiteR2.placement_ne_mixed`.

## T3 constants and construction

For the input centre chart C and radial field R, obtain the globally smooth
flow F from the T1 hypothesis. Choose s > 0 with
40 * exp (-s) < min C.r 1. Choose e > 0 with 40 * e < C.r.
For the implementation take a = min C.r 1 / 80, s = -log a,
and e = a. This gives isotropic scaling and an exact smaller box image.
The positive diagonal map A(x,z) = (exp(-s) * x, e * z) preserves the model
domain and face. It sends the radius-40 closed region into `haBox ... C.r`.
Set tube(w) = F(C.chart(A w), -s) and
inv(y) = A.inverse(C.inv(F(y,s))).

| HAUnadaptedTube field | Supplier |
| --- | --- |
| tube | The displayed flow/chart formula |
| smooth | Smooth positive scaling, C.smooth, global joint smoothness from T1 |
| isOpen_image | Relative subbox image under C is open using C.isOpen_image and C.inv_smooth.continuousOn and fixed-time flow is a homeomorphism |
| inv | The displayed explicit inverse |
| inv_smooth | C.inv_smooth, the forward flow, inverse positive scaling |
| left_inv | Flow group law and zero-time law, C.left_inv, inverse scaling |
| core | Prove t -> S.core(exp(-t)*x) is an integral curve for t >= 0 and norm x <= 1, apply NativeFlow uniqueness and continuity at 0, then use C.core and the flow inverse |
| face | C.face, positive scaling, T1 preservation of sideSet and eliminate mixed via the site theorem |
| off_face | C.off_face, positive scaling, T1 preservation of both sides and the definition of interiorStratum |
| in_V | C.in_G and R.support and T1 support invariance and stationarity off support imply invariance of G |

Only core points with norm at most 1 enter the radial-field identity.
The radius-40 part uses the chart and explicit inverse.

## T4 constants and construction

Let T be the input unadapted tube. Its pushed radial field Z has smooth rate
D = d rho(Z) on the open tube image. The rate is positive on the compact
attaching sphere by S.transverse and T.core. Use the open positive-rate
region O+ = image(modelOpen) intersect {D > 0}. Choose finitely many smooth
bumps f_i with compact supports contained in O+, whose unit plateaux cover
the attaching sphere. Set b = 1 - product_i (1 - f_i). Then b is 1 on an
open neighbourhood of that sphere, and tsupport b is a compact subset of O+.
Set Y = (b / D) Z globally. The support condition supplies smoothness through
the zero extension. On tsupport b, continuity and compactness also give a
positive lower bound for D. Points with x=0 have D=0, so a neighbourhood of
each such point is disjoint from tsupport b.

### HTAField obligations

* Smoothness uses T.smooth, T.inv_smooth, tangent-map smoothness and compact
  support inside the open image. Smooth division is used on O+, where D > 0.
* Tangency follows because the coordinate field has zero normal component.
* `haD N.rho Y = 1` on the open unit plateau follows by the chain rule and b=1.
* Direction x/norm x and z are first integrals. The field vanishes near x=0.
* The support is compact and lies in G, allowing T1 and G-invariance.

### HTAMap obligations

For x != 0 use q(x,z) = chi(z) * (c - rho(T(x/norm x,z))), where
chi(z) = smoothTransition(2 - norm z squared). This is 1 for norm z <= 1
and 0 for norm z squared >= 2. A uniform staying time a > 0 and an open
starting region R follow from ha_stay applied to the unit-rate plateau.
Choose e > 0 with e <= 1/80 so every attaching slice (x,e*z) of the closed
radius-40 model maps into R and satisfies |q| < a. The uniform shrinking
lemma supplies this choice from compactness and q(x,0)=0. It also gives
norm(e*z) <= 1/2, hence chi(e*z)=1. The cutoff depends on the normal first
integral. Where direction is undefined, the ambient field vanishes on a
neighbourhood, which supplies the smooth identity extension of the map.
Define Theta by the Y-flow for this time. Its inverse uses the negative
time. Constancy of time along flow lines gives both inverse laws.
The level law on the staying neighbourhood sends the unit-radius slices
to rho=c. `neatLevelTarget_holds` identifies that level with frontier X.
Theta fixes every core point because q(x,0)=0.

| HTLocalTube field | Supplier for Theta o T o (id,e) |
| --- | --- |
| tube | The displayed composition |
| smooth | HTAMap joint smoothness, T.smooth and positive normal scaling |
| isOpen_image | Positive normal subbox is relatively open in modelOpen and T inverse and open image and Theta homeomorphism |
| inv | Inverse normal scaling o T.inv o Theta.inverse |
| inv_smooth | HTAMap inverse smoothness, T.inv_smooth, inverse normal scaling |
| left_inv | The three explicit left inverse laws |
| core | Normal scaling fixes z=0, T.core, Theta fixes the core |
| face | T.face and Y-flow preservation of the ends |
| off_face | T.off_face and Y-flow preservation of both ends |
| in_V | T.in_V and Y support contained in G |
| adapted | HTAMap level law and neatLevelTarget_holds |

The prescribed fallback is available after HTAField exhausts its three
official strikes. Its parametrised half-space inverse-function plan must
be recorded here before attempting it.

## Verification

Probe every module to exit 0 before its official build. Each module has at
most 400 lines. Update HANDOFF.md after each module. HTAAudit walks actual
constant dependencies, throws on missing names and on every axiom outside
propext, Classical.choice and Quot.sound. Official receipts stay in build/.
