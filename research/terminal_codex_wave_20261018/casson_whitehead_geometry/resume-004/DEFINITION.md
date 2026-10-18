# Preferred framing: fixed definition and planned geometric calculation

All resume-003 formulas and evidence are frozen. New sources import its exact
`objects-final` prefix read-only. The current STEERING.md confirms resume-004 and the newer user instruction.

The intrinsic definition chosen here is: the fixed parallel induces the zero
map on integral first singular homology into the complement of the fixed
core **in the original unit S3 in C2**. Since the source is a circle, this says
its fundamental cycle is zero. It is the usual zero-linking condition,
independent of the sign used to identify meridians with Z. For the marked-pair
consumer it specifies the preferred longitude class in the knot complement;
one must still transport that class under the actual relative comparison.
It is not replaced by normal-coordinate winding or by a diagram integer.

The read native circle winding/homology files compute actual first-homology
actions but do not identify a geometric knot longitude. The read
PolygonComplementHomology file proves complement H1 ≅ Z for PL circles in
E3, without furnishing the required analytic intersection formula for these
curves. OpenCoverSphereLinking is a Mayer–Vietoris realization statement,
not a classical link crossing-number API. No generic knot library is being
introduced on the basis of that name.

A concrete necessary producer is the following. Extend the actual core
formula over the closed unit complex disk with coordinates (s,t):

  F_b(s,t) = (sqrt(1-|N|²) exp(3πis/2), N),
  N = 1/2+t/8+i epsilon*s*t/8.

This is a **disk map**, not an assumed embedded Seifert surface. Its boundary
is literally the frozen core. The frozen reflected corrected parallel has,
for q=x+iy on the unit circle and d=1/200,

  rho = 1+d(x²-y²), X=rho*x, Y=rho*y,
  P_b(q) = (sqrt(1-|M|²) exp(3πiX/2), M),
  M = 1/2+Y/8+i epsilon*(X*Y+2*d*x*y)/8.

The proved exhaustive intersection list is:

  q=1:   (s,t)=(-197/600,0),
  q=-1:  (s,t)=(197/600,0),
  q=i:   (s,t)=(0,199/200),
  q=-i:  (s,t)=(0,-199/200).

The new sources prove equality with the actual frozen parallel, classify ALL
intersection parameter pairs by a Fin4 equivalence, prove interiority and
nonzero derivative determinants, and compute the sign sum over the entire
actual intersection type. The original real-coordinate outward sphere frame
has determinant +1, and both longitude lifts give the same frame at each
intersection. This is a derivative/intersection certificate. A later
homology/intersection bridge must
identify this count with the intrinsic class above. Neither a local frame
determinant nor a numerical crossing sum discharges that bridge.

The original published convention (Freedman p.377) is signed intersections
of spanning surfaces and normal displacements, and warns that the raw
self-plumbing product has twice the signed-kink linking. The p.394–395
marked-pair statement remains setwise; no arbitrary-parameter smooth
isotopy requirement is imposed here.

Component convention to keep explicit: the dotted component is the boundary
of the deleted disk, D={(0,w):|w|=1}; the reference cancellation generator
R={(z,0):|z|=1} is its meridian/Hopf partner, NOT D. Our candidate lies in
Re(w)≥3/8 and the full small R tube in Re(w)≤1/8. Thus replacing the dotted
component by R would give a split pair (separated by Re(w)=1/4 in S3), not a
Whitehead link. The two annular crossings alone do not prove recognition of
the intended pair (D,C). This convention distinction is an actual geometric
constraint on any later recognition claim.

The exact formal target is `ClaspSpanning.ZeroFraming` in
`ClaspZeroFraming.lean`. It is a definition only. The new certificate is
`actual_intersection_sign_sum_zero` with `intersectionEquiv`,
`all_intersections_interior`, `all_intersections_regular`,
`outwardFrame_det`, and `intersection_frames_agree`. The disk map is proved
noninjective; no embedded Seifert-surface theorem is claimed.
