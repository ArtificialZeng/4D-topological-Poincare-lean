# Actual compactly supported model corner shear

Construct an actual K:E4≃ₜE4 in the same E4 as the frozen PolygonalCorner.
K fixes the entire incoming halfspace x0≤0. For all 0≤t≤1,
K(t•e0)=t•e0+t•e1=positiveShear(t•e0). More generally the same exact
formula holds on the x1=0 cross-section with 0≤x0≤1, |x2|,|x3|≤1.
K and its inverse are identity outside the EXPLICIT compact box
[0,2]×[−4,4]×[−2,2]×[−2,2]. Thus each actual moved-set closure is compact,
and the explicit box is Bornology.IsBounded, supplying the existing
exists_chart_extension_fixed_outside support hypothesis.

Actual witness: reorder E4 as Base3×R, where Base3 coordinates are x0,x2,x3
and the last scalar is x1. Apply reference Homeomorph.graphShift with fixed
endpoints −4,4, graph value
δ(t,x2,x3)=max(0,min(t,2−t))·hat(x2)·hat(x3),
hat(s)=max(0,min(1,2−|s|)). This is continuous, lies in [0,1], is zero
outside the stated base box, and equals t on the required cross-section.
GraphShift supplies the ACTUAL PL inverse and both-direction continuity,
not an assumed homeomorphism. Its scalar interpolation generally differs
from translation away from x1=0; no full open-collar positiveShear equality
is promised.

Prior read-only reuse check: DS AnchoredTubeGeometry 1888-line snapshot
SHA52c6ac38154757672973008961a951b0f37d8d487a3340875638d4d4f9895f55
has positiveShearAt/shearSeq with time-only cutoff, no transversecompact
support producer. We neither edit nor import its changing author source.
This target is the compact-support gap, not another finite-shear sequence.

No arbitrary existing TOP frame, prescribed corridor, normal tube or global
proper ray is an input or conclusion. No mathematical output certificate is
an input. All old/frozen sources and Git remain unchanged. Author gate and
independent peer acceptance are separate.
