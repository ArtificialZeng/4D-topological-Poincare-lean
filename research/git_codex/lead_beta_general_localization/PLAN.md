# General beta localization plan

Status: conditional infinite-layer route PROVED and audited; actual marked-cut producer OPEN.
Original Poincare theorem INCOMPLETE.

B10 needs arbitrary positive continuous SOURCE majorants for the same map
q=realizedBetaMap B r, fixed on the full range B.collar. Infinity may be an
accumulation point of singular fibers. No compact active core is assumed.

We will prove a layer theorem for a proper surjection q:X→Y and protected A.
Choose a locally finite closed compact cover B_n of Y. Distinct layers overlap
only in designated walls W_n. Each compact saturated layer q⁻¹(B_n)→B_n has
a **capped sphere presentation**: homeomorphisms of source/target layers onto
closed subsets F_n,L_n of S4, and a continuous surjective f_n:S4→S4 whose
restriction commutes with q, with f_n⁻¹(L_n)=F_n. A closed regular C_n protects
the cap outside L_n, the walls and A. Finite-large-fiber control and nowhere
density are required for each capped map. These are geometric/control inputs,
not fields asserting homeomorphisms or majorant approximation.

The accepted sphereUniform_holds gives a sphere homeomorphism fixed over C_n.
Fixing the caps proves exact layer preservation, so it restricts to the layer.
A positive minimum of continuous metric-error control on the compact source
layer gives error below the requested majorant. Wall agreement gives both
pasting compatibility and cross-layer reflection. Imported LayerPasting then
gives the global homeomorphism. Infinitely many nontrivial layers are allowed.

Actual remaining geometric property: D(beta) admits a cofinal saturated compact
layer cover with these compatible regular caps (on the interior; followed by
the accepted same-collar splice). Finite nullity permits regular scalar walls,
but DOES NOT prove those walls tame or give capped sphere presentations.
The alpha route instead has compact star-like shrinking on arbitrary layers;
unknown beta gaps cannot be substituted for star-like fibers. A cap producer
must preserve the same actual relation and collar, obtain source/target cap
manifolds from the CH end geometry, and transport B8 control to the capped maps.

No supplied theorem currently proves that extra geometric property for actual
D(beta). The reason it is the appropriate property to seek is that end layers
with paired spherical regular boundaries can be capped by balls, extending the
map on the added caps by the common boundary marking. Merely choosing generic
levels of a proper scalar function supplies no such spherical boundaries.
We will not assert that nullity or the frozen betaSphereControlTarget proves it.

The formal adapter will conclude literal actualBetaRecognitionTarget B r from
named properness/model, interior/saturation/collar, and capped-layer inputs.
This completes the analytic layer localization conditional on that precise
geometric hypothesis, while honestly leaving its actual CH producer open.

## Refinement proved during implementation

`BandMarking q B` records one sphere homeomorphism h with
q⁻¹B=h⁻¹B, q=h on the source frontier, and a regular target boundary.
`cappedLayer_of_marking` constructs the capped map: q on q⁻¹B and h outside.
It proves continuity, surjectivity, exact saturated-layer comparison, inherited
finite-large-fiber control, inherited nowhere density, and regular exterior
caps. Thus a marked-cut producer need not independently re-prove B8 for each
capped map. `beta_scalar_layers` already obtains compact regular scalar walls
from the precise frozen betaSphereControlTarget, but not BandMarking.

A possible route to the remaining markings is to use target radial sphere walls
and regular anchors, apply the relative sphere theorem protecting all chosen
walls/anchors, and prove that the resulting homeomorphism preserves the same
nested regions (using connected complementary regions). That preservation and
its compatibility with the chosen collar have NOT been proved here. Scalar
walls alone, as currently supplied, are not certified radial spheres. This is
an explicit remaining topological construction, not a consequence claimed from
nullity or properness alone.
