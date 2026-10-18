# Actual model and reference reuse

The new reference use is exactly Homeomorph.graphShift in the pinned
DifferentialGeometry/Topology/Homeomorph/Graph.lean. Its whole 179-line proof
was read: intervalShift is a two-piece affine interpolation on [a,0,b],
identity outside [a,b]; the inverse replaces the zero break by the displaced
break f(base). Both inverse identities are proved by interval cases and
nonzero denominators from a<f<b. Joint inverse continuity uses those same
strict denominators. We rebuild this reference module in our own prefix and
check its module-owned proof terms in addition to our new consumer.
No private intervalShift theorem is accessed from the consumer.

Our delta is a concrete continuous product of three cutoffs. Tent t is zero
for t≤0 and t≥2, equals t for 0≤t≤1, and lies in [0,1]. Hat u equals one
for |u|≤1, is zero for |u|≥2, and lies in [0,1]. Thus delta lies in [0,1],
strictly within the scalar endpoints −4,4, for EVERY base point. No requested
range, homeomorphism, support, or isotopy certificate is assumed.

The E4→Base×R chart is an actual permutation of the SAME four coordinates,
((x0,x2,x3),x1), with actual inverse assembled from the four coordinates.
Both directions are continuous in the actual Euclidean topology. We conjugate
graphShift by this homeomorphism; no full injectivity or arbitrary chart
trivialization is put in as a hypothesis.

Reference graphShift_apply_zero gives exact agreement on x1=0 with
0≤x0≤1, |x2|,|x3|≤1, including the whole [0,1] axis. On that cross-section
our delta equals x0. The theorem additionally identifies the image with the
EXISTING frozen PolygonalCorner.positiveShear, not a newly stipulated map.
For x1≠0 the PL scalar slopes generally differ from translation, so there
is NO full open-neighbourhood equality with positiveShear claim.

Outside baseBox, at least one of the three cutoff factors is zero. Outside
the scalar Icc[-4,4], graphShift is literally identity. These two cases prove
identity outside the explicit physical box in natural coordinate order
[0,2]×[-4,4]×[-2,2]×[-2,2]. The box is an image of a product of four compact
real intervals under the actual split inverse. It is compact, hence bounded
and closed. The closure of each moved set lies inside this SAME box. Inverse
fixing follows from the actual homeomorphism's injectivity and forward fixing,
not a separately assumed inverse support certificate.

The whole incoming x0≤0 is fixed forward and backward because the tent is
zero there. No compact-support identity neighbourhood containing the bend is
asserted. The genuine t=1 calibration gives K(e0)=e0+e1 and K≠id, while
another calibration checks both directions at 10e0 and the whole incoming
halfspace. Their native terms receive strict axioms/safety checks.

The frozen prior corner module is a nonauthor internal-peer dependency,
with this engineer its author. It supplies actual E4/e0/e1/positiveShear
identity, not the desired compact map. Historical internal-peer versus root/
opposite-agent acceptance limits remain unchanged. Native/source-main pairs
are reused read-only with actual physical bindings; no old closure is rebuilt.

Concurrent DS owns finite shear sequences. Read-only snapshot review found
its current positiveShearAt/shearSeq have time-only cutoffs and unbounded
transverse support. We import none of that changing author source and do not
replicate a sequence, arbitrary incoming TOP frame matching, corridor/tube
assembly, global proper rays, S2, or the Poincare theorem.
