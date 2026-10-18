# Independent source-level mathematical review

Reviewer: gpt-6.1-sol, max. All seven frozen target files were read in full.
The reviewer authored none of them. These notes concern the source mathematics;
the separate official native gate records compilation and declaration safety.
No source defect was found in the stated bounded results.

## Same original objects and actual disk

All mathematical targets use namespace `Poincare4D.ReverseClasp`. The old core,
reflected corrected parallel, original SphereThree, UnitDisk and normal Disk
are imported unchanged. SphereThree is literally the complex-pair subtype
norm(z)^2+norm(w)^2=1; UnitDisk is the closed complex unit ball; the tube normal
disk has radius 1/100 and its frozen parallel has normal radius 1/200.
The Boolean signedUnit is +1 for false and -1 for true. The normal-disk
conjugation in orientedTube occurs for BOTH signs. The correction exponent is
-2 for false and +2 for true, just as in accepted resume005.

ReverseClaspDisk defines rho(s,t)=1+(s^2-t^2)/200, X=rho*s, Y=rho*t, and
M=1/2+Y/8+i*eps*(X*Y+s*t/100)/8 on the ACTUAL original closed disk.
The component estimates give norm(M)<=4/5, so the original positive height
sqrt(1-norm(M)^2) is valid. Multiplication by the original Circle.exp phase
(3*pi/2)*X gives exact original sphere membership, and continuity is proved.
The boundary equality is literal equality to sphereParallel b, using the
previously proved original-coordinate parallel_normal and parallel_first.
It is not a disk defined by a desired comparison image, nor by a homology value.
No injectivity or embedded spanning surface is asserted or needed.

## Exhaustive core preimage and exact irrational roots

The equation core_intersection_iff is an actual equivalence to all three
normal/phase equations, with height cancellation justified by positivity.
The sign cancels by explicit Boolean cases, not by dropping an equation.

If t is nonzero, the normal equations imply (x-X)*rho=s/100. Since rho>=199/200
and |s|<=1, the source proves the adequate weaker bound |x-X|<=1/50. The exact
Circle.exp period gives x-X=(4/3)*m for an INTEGER m; the bound forces m=0.
Consequently s=x=0 and rho=1-t^2/200<1, while the circle equation forces |y|=1.
The actual y=Y=rho*t has modulus strictly below 1, including the endpoint
possibilities |t|=1. This excludes every nonreal source point.

For t=0, y=0 and x=+1 or -1. The bound |X|<=201/200 excludes every phase
period except m=0 or 1 for x=1, and m=0 or -1 for x=-1. Thus the complete list is:

| k | cubic(root k) | core parameter | phaseShift |
| --- | ---: | ---: | ---: |
| 0 | 1 | 1 | 0 |
| 1 | -1 | -1 | 0 |
| 2 | -1/3 | 1 | 4/3 |
| 3 | 1/3 | -1 | -4/3 |

The cubic is s+s^3/200 and is proved strictly increasing on ALL real numbers.
The IVT with its actual endpoint values +/-201/200 proves existence at all
four levels. Strict monotonicity proves uniqueness; Classical.choose selects
only from those proved existences. The roots are not approximate numerical
inputs. Their proved strict intervals are (9/10,1), (-1,-9/10), (-1/3,-3/10),
(3/10,1/3), respectively. Their punctures are distinct and interior, with
pairwise distance>=1/2. puncture_intersection proves every branch is attained;
disk_hits_core_iff proves these are the ENTIRE preimage of the actual core.
No finite-preimage, root equation or uniqueness conclusion is an input.

## Direct actual core-complement assembly

ReverseClaspAssembly uses A=UnitDisk minus the four new punctures and the
ORIGINAL core complement C_b=SphereThree minus range(sphereCurve b).
The exact preimage result supplies MapsTo for reverseDisk:(D,A)->(S3,C_b).
The original circle boundary misses the punctures and its restricted image is
EXACTLY the old parallelInComplement b. Hence the group in the new assembly
is the actual ZeroFraming target group, unlike the opposite complement in the
accepted005 old disk producer. No link-order symmetry or detection is used.

The four radius 1/1000 balls in the disk subtype are open and disjoint; A is
open and their union with A is D. The native disjointRelativeHomologyIso and
its component law apply with all geometric premises discharged. The actual
disk-relative class is the inverse connecting isomorphism of the contractible
disk applied to the actual boundary homology. It does not take a wanted
knot-complement class as input. Concrete coproduct/direct-sum reconstruction
gives four actual relative classes, not assigned integers. Pair-map naturality
and the literal boundary equality give frozen_parallel_homology_sum b c for
EVERY c in actual integral H1(Circle), with no generator or nonzero assumption.

## Exact reflected-tube parameters and common meridians

Let x_k=Re(corePoint k), d_k=x_k-level k and B_k(z)=X(z)+d_k+iY(z).
The recovered input normal parameter is
N_bk(z)=(norm(B_k(z))-1)+i*eps*(d_k*Y(z)-Re(z)*Im(z)/100).
The imaginary sign is required by the old tube's conjugation: the tube outputs
(eps*(X+d_k)*Y - Im(N_bk))/8, which is exactly eps*(X*Y+s*t/100)/8.
The radial factor and phase(B)=B/norm(B) recover B literally, and the phase
shift omega*d_k is an integer multiple of 2*pi. Thus reverseDisk_in_tube is an
actual original-coordinate equality, not a presumed tubular comparison.

Its intermediate nonzero/size premises are genuinely produced on normalDomain:
this explicit open set requires norm(z)<1, distance to root k<1/1000,
B_k(z) nonzero and norm(N_bk(z))<1/100. It contains the actual root, since
B_k(root k)=corePoint k and N_bk(root k)=0. domainDiskPoint and domainParameters
are actual continuous maps with their required subtype conditions proved.
No empty neighborhood or outside-normal-disk parameter is being used.
normalCoordinate_zero_iff uses the exact global preimage and puncture separation
to prove the ONLY zero on this domain is the kth puncture.

The result is parameter recovery/factorization into the frozen embedded tube;
it does not assert an unproved ambient open-chart homeomorphism.
meridianAt_homology compares the actual radius 1/200 oriented normal circles at
ALL circle parameters via accepted H1 product decomposition on the actual tube
torus. Constant longitude contributes zero. No common meridian generator,
nonvanishing class, or H1(complement)=Z is assumed.

## Real derivative and genuine local singular H2 action

The source/target normal-coordinate planes are both complex numbers regarded
as two-dimensional REAL normed spaces. At the real root, B_k is +/-1, so its
squared norm is1 and differentiating its square root is justified. The full
Frechet derivative, not only two separately asserted columns, is proved to be
the invertible real diagonal map with entries
  a_k=x_k*(1+3*root(k)^2/200),
  b_bk=eps*(d_k*(1+root(k)^2/200)-root(k)/100).
Nonzero entries follow from the proved root intervals and positive rho.
The inverse diagonal is explicitly constructed. The determinant is computed
in the actual (1,i) complex real basis. Its signs are (-,-,+,+) for false and
(+,+,-,-) for true. They also agree algebraically with root's proposed bracket,
but the paper calculation is not used as a Lean premise.

actual_normal_local_homology centers the ACTUAL N at root k and applies the
native exists_ball_relative_homologyMap_eq_derivative. Its hypotheses are
proved zero value, actual HasFDerivAt, a neighborhood of 0 supplied by the
translated open normalDomain, and actual continuity. The native derivative
homotopy lemma proves a punctured-ball nonvanishing homotopy using the
invertible derivative estimate; it does not require the desired local degree.
The result supplies positive r, a whole ball mapping into normalDomain,
the actual restricted normal map h and its punctured pair condition.

With J the ACTUAL local-neighborhood excision isomorphism, the source proves
h_* composed with J^{-1} equals A_* by restriction naturality and cancellation.
It then uses native integralRelativeHomologyMap_linearEquiv_eq_det_sign and
finrank_R(C)=2 to obtain localSign(b,k) times identity on H2(C,C-minus-zero;Z).
This is a real induced singular-relative-homology map identity for every local
class, not a determinant assigned to a geometric linking number. The native
API proof and hypotheses were inspected; the specialized assembly matches its
finite-dimensional argument. No local-homology action is an input theorem field.

## Whole-class localization: exactly what is and is not proved

localizedDiskClass k c pushes the WHOLE actual diskRelativeClass c along
translateDisk:p->p-root k, as a pair map from (D,A) to (C,C-minus-zero).
A excludes all four punctures and in particular root k, so this pair map is
valid. It does not select the kth excision component by definition.

originDiskClass c is the actual plane connecting isomorphism inverse applied
to the ordinary circle inclusion. For all t in the unit interval,
norm(t*root k)<=abs(root k)<1, so q-t*root k stays nonzero. The displayed
boundaryTranslationHomotopy is continuous with the actual endpoints. Connecting
naturality and homotopy invariance of the actual boundary maps prove
localizedDiskClass_eq_origin for arbitrary c. No integer coefficient, generator,
nonzero-meridian assertion or wanted complement value is buried in this class.

There is still NO theorem identifying the separately extracted localDiskClass
with this whole-class localization after translation and shrinking to the
ball r supplied above. In particular the other three summands have not yet
been shown to vanish under the localization map. There is also NO theorem
composing the actual tube factorization with the punctured boundary to remove
its longitude component and compare the nonzero normal coordinate radially
with the fixed radius 1/200 common meridian. Neither gap is hidden by the class
normalization definition. The packet does not prove
localContribution b k (localDiskClass c k)=localSign b k • normalMeridian_* c,
and therefore does not prove ZeroFraming. Casson007 was neither read, imported
nor credited. No framed recognition, Whitehead recognition, Casson standardness
or original Poincare completion is asserted.
