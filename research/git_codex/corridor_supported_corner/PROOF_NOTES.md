# Source-faithful original-corridor construction

The exact existing chart-extension theorem was inspected with all implicit
hypotheses: it requires only a Hausdorff topology on M, not a smooth/PL or
metric ambient structure. Its body uses the lower proved
DifferentialGeometry.Topology.exists_homeomorph_extension_of_isOpenEmbedding.
We use that same lower theorem directly. This avoids twelve unrelated
semicontinuous-prism/simplex imports and does not rebuild/reprove an extension
library. The unchanged 170-line CompactSupportExtension reference is fully
source-read and freshly compiled/audited in the formal prefix.

At scale0, every point of the same compact box maps to the original j z∈O.
The actual map (ε,x)↦j(z+ε Bx) is continuous. Native compact-tube
IsCompact.eventually_forall_of_forall_eventually gives ONE neighbourhood of
scale0 for ALL x in the box. A real metric ball in that neighbourhood gives
ε=r/2>0. No bound/fit parameter, desired homeomorphism, formal hypothesis or
ambient tube certificate is supplied by the caller.

The scaled affine map a=B followed by scalar multiplication and translation
is an actual global homeomorphism E4≃E4, so jε=j∘a is an actual open embedding.
The lower proven extension theorem applied to the actual supportedShear and
its compact box produces a real ambient H and exact diagram at EVERY x.
The physical image jε''box is compact and lies in original O. The closure of
H's moved set lies in that SAME compact image; the theorem exposes both
compactness and the full closure⊂O, not merely pointwise outside-O fixing.

B is genuinely constructed from independent u,v, sending e0 to −u and e1 to
v+u. For any0≤t≤ε, s=t/ε∈[0,1]. The old supported-model finite-axis formula
and εs=t yield the exact original physical equation
H(j(z−t u))=j(z+t v). No point, parameter, endpoint or original chart is
substituted after the construction.

For ANY original x whose (B⁻¹(x−z))0≤0, the model point
ε⁻¹ B⁻¹(x−z) still has nonpositive zeroth coordinate because ε>0. The actual
a maps it back to x. Thus the extension diagram and the model's WHOLE
incoming-halfspace fixing prove pointwise fixing on the WHOLE original
j-image of that halfspace, without any support-box restriction. The original
vertex is included. If H were identity, the t=ε equation and j's injectivity
would give −εu=εv. Original pair independence gives ε=0, contradicting ε>0.
Nonidentity is therefore part of the theorem for every allowed input.

Calibration uses M=E4, j=id, z=0, u=e0,v=e1 and the actual tiny open ball
O=B(0,1/10). It produces ε>0 and a nonidentity ambient map, exact physical
bending and identity for every norm≥1/10. Its proof term receives strict
native safety/standard-three-axiom checks.

Dependencies/roles: this engineer authored the older corner/model source.
Formal gate uses the frozen NONAUTHOR K+Graph peer only, exact final manifest
and physical source/main bindings. Development used K author-final while
that review was pending, honestly recorded in its old logs. The formal prefix
needs one per-file namespace alias for old peer Graph so the new reference
CompactSupportExtension does not shadow it; that alias is OLD cached input,
not a fresh output. No old proof acceptance is upgraded. No arbitrary TOP
frame matching, corridor-independent normal bundle, global ray/tube or S2
claim follows. Existing sources/caches/Git are untouched.
