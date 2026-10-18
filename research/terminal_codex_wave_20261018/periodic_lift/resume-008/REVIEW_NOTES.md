# Independent mathematical inspection notes

Reviewer: gpt-6.1-sol, max. No target source was authored by this reviewer.
These are source-inspection findings; the fresh-gate result is recorded separately.

## Actual product and circle homology

`ClaspHomologyProduct.lean:50` assumes path connected topological X and Y,
explicit basepoints x and y, and an arbitrary class in integral H1(X×Y).
It proves the sum of the two axis/projection maps is the identity. The proof
uses the actual fundamental-group product equivalence and the accepted
HurewiczOne surjectivity/naturality, rather than inputting a homology-product
isomorphism. The explicit End.of/asHom conversions match the current native
fundamental-group representation. The homology maps are the actual singular
homology functor maps; constant maps vanish in degree 1.

`pair_homology` needs path connectedness only of X and Y, not of the arbitrary
source S or of a later knot complement. Its circle×circle use has concrete
basepoints (1,1). Circle multiplication, square and inverse then induce addition,
2 times identity and negation, respectively. `signedPower_homology` handles
false exponent -2 and true exponent +2 for every actual circle homology class.
No choice of generator, winding-to-linking theorem, or geometric homology value
is an assumption.

The port is explicitly attributed to native FirstHomologyProduct. The target
does not import that unbuilt module: its direct imports are ClaspZeroFraming and
the actual native fundamental-group Product module. The ported proof itself is
owned compiled code subject to the fresh census.

## Literal corrected parallel in the core complement

The original sphere is the subtype of complex pairs satisfying
norm(z)^2+norm(w)^2=1. `CurveComplement b` removes the actual sphereCurve b.
`normalCircle u` is u/200 in the original whole radius-1/100 normal disk, not its boundary
or a rescaled replacement of that disk. Its norm is proved exactly 1/200.

The actual map T_b(q,u)=orientedTube b(q,u/200) misses the core by the previously
accepted full-tube embedding: equality with a zero-normal point would equate
normal norms 0 and 1/200. The target thus constructs an actual map from the
parameter torus into the original core complement without an avoidance input.
L_b(q)=T_b(q,1) uses the original halfNormal=1/200; M_b(u)=T_b(1,u).

The frozen orientedParameters is identity on the circle and complex conjugation
on the normal disk, for BOTH Boolean values. The sign Boolean changes the
crossingHeight and the correction exponent. The reflection is retained inside
T_b, L_b, M_b and the frozen parallel; no reflection is removed or applied twice.
`frozen_parallel_factorization` is a literal pointwise equality proved by rfl,
using exactly the frozen parallelParameter (q,q^c_b/200), c_false=-2, c_true=+2.
Consequently the closed theorem, with only b and c inputs, is
P_b* c = L_b* c + c_b • M_b* c in H1(SphereThree minus core_b).
The term called normalMeridian is this specified actual circle map; its class
has not been identified as a chosen oriented ambient meridian generator.

`zeroFraming_iff_longitude_relation` is a correct consequence of that equality:
ZeroFraming b iff every L_b* c is -c_b • M_b* c. It proves an equivalence, not
that either proposition holds. The author explicitly says this, and this review
does not require the unasserted framing conclusion as an acceptance condition.

## Four-puncture excision in the parallel complement

The second complementary space is B_b=SphereThree minus sphereParallel b,
not CurveComplement b. The target reuses the literal frozen spanningDisk map
from the original closed complex unit disk D. That map is already proved
noninjective; no embedded spanning surface is assumed or needed here.

`disk_hits_parallel_iff` uses the exhaustive accepted intersectionEquiv, not a
hypothesized list. The complete preimage is precisely axisP(Fin 4), with actual
points -197/600, 197/600, +i199/200, -i199/200 and corresponding parallel circle
parameters 1,-1,i,-i. Each puncture is strictly inside D. The original boundary
circle therefore lands in A=D minus axisP(Fin 4), and its disk image is the
original core. This builds the actual restricted maps into B_b.

The finite coordinate calculation proves pairwise distances at least 1/2.
Each U_k is the open radius-1/1000 ball in the native UnitDisk subspace.
The four U_k are pairwise disjoint, A is open as a finite-set complement, and
(union U_k) union A equals all of D. These are exactly the premises of the
native disjointRelativeHomologyIso in degree 2. No unproved normal-coordinate
chart, transversality, local degree, or orientation is hidden in that invocation.

The actual disk D is contractible by convexity of the closed complex unit ball
and its concrete zero point. The degree-1 connecting equivalence uses the
vanishing of H2(D) and H1(D), with the nonzero-degree premise discharged.
The inverse connecting map sends the literal punctured boundary homology to
`diskRelativeClass c`; it does not take a desired target class as input.
Excision's inverse and the concrete ModuleCat coproduct/direct-sum isomorphism
give actual classes localDiskClass c k in H2(U_k,U_k intersect A).
The finite direct-sum reconstruction is proved using actual component inclusion
maps and the native excision component law.

`spanningDisk_mapsTo` constructs the pair map (D,A) -> (SphereThree,B_b).
The native connecting-map naturality equation, the proved original boundary
identity, and finite reconstruction give the closed theorem
core_b* c = sum_k localContribution b k (localDiskClass c k) in H1(B_b).
Each contribution is the actual local pair inclusion, followed by the frozen
disk map on relative homology, followed by the actual connecting map.
Its only inputs are b and c. This genuinely discharges an excision/assembly
premise; it does not disguise a desired vanishing conclusion as an input.

## Scope and next consumer

There is no source defect found in these bounded producers. The four local
relative classes and their images are not evaluated as signed copies of one
common meridian. The previously accepted (+,+,-,-) determinant data and its
sign reversal are not such an evaluation. Even a future proof of zero for the
sum would concern the core in the PARALLEL complement. ZeroFraming asks for
the parallel in the CORE complement. Neither a link-order symmetry/duality nor
a direct bounding chain for that target is proved here. Root's reverse-disk
consumer can use the supplied actual product/excision mechanisms, but its own
geometric producer and sign/transport obligations remain separate.

The marked standard dotted circle D={(0,w):|w|=1} is distinct from the reference
core R={(z,0):|z|=1}; StandardDottedComplement deletes a first-coordinate
neighborhood. The separated R/candidate pair does not decide the intended
D/candidate picture. The full-tube lower bound is Re(w)>=1/3; >=3/8 applies
only to the core. No current theorem needs a stronger tube bound. No claim of
Whitehead recognition, geometric linking, Casson standardness, full marked
gluing comparison, or completion of the original Poincare formalization follows.
