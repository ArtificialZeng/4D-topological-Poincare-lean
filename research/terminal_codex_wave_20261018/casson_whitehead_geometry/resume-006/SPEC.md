# Resume006 exact direct framing target

Only resume006 writes. Frozen003/004/005 and author evidence are read-only.
Model gpt-6-astra, ultra. Native official Lean4.35 with own objects, exact frozen
005/004/003 objects-final prefixes, and supplied native LEAN_PATH only.

The literal target is ClaspSpanning.ZeroFraming b for the unchanged original
sphereCurve and parallelInComplement. The working space is the original core
complement in SphereThree. No target or knot is redefined. Root's
ROOT_REVERSE_DISK_20261018.md is a proposed paper calculation, not a premise.

Construct G on the original UnitDisk with rho=1+(s²-t²)/200, X=rho*s,Y=rho*t,
M=1/2+Y/8+i eps*(X*Y+s*t/100)/8, and first coordinate
sqrt(1-|M|²)*exp(i*(3pi/2)*X). Prove its sphere membership, continuity, and literal
boundary equality to the frozen reflected corrected parallel. Prove all core
intersections and their local normal geometry. G is a disk MAP; no embedding is
assumed. Then derive the target class by actual relative excision/connecting
naturality, and evaluate its local contributions in the actual core complement.

Pending: local pair-map normal coordinates, local homology evaluation with
orientation, and common-meridian transport along the actual orientedTube.
No H1(complement)=Z, nonzero meridian, Alexander duality, link-order symmetry,
Whitehead recognition, or desired vanishing is supplied as an assumption.
Zero framing would still not prove framed relative recognition or the complete
generator-seam/retained-torus comparison. Original Poincare remains incomplete.

## Completed within this run

All six full mathematical sources compile during development. Root's proposed
reverse disk has been constructed as an actual continuous map to the original
sphere, with literal boundary equality to the unchanged reflected corrected
parallel. Its exact core preimage is four unique interior cubic roots; no
root equation or finite-preimage assertion is assumed.

`ReverseClasp.frozen_parallel_homology_sum b c` now directly represents the
actual target H1 class in CurveComplement b as the four actual relative-class
contributions. This eliminates link-order symmetry/detection from this route.

The recovered reflected-tube normal coordinates are, for each root k,
  d_k = Re(corePoint k) - level k,
  B_k(z) = (X(z)+d_k) + i Y(z),
  N_bk(z) = (|B_k(z)|-1) + i eps*(d_k*Y(z)-Re(z)*Im(z)/100).
An explicit open normalDomain surrounds the actual root. On it the entire
reverse disk equals the unchanged orientedTube at phase(B_k), N_bk; these
parameters fit the full frozen normal disk. N_bk vanishes exactly at that
puncture. These are derived original-coordinate formulas, not comparison
images. Actual radius-1/200 meridians at all circle parameters induce the same
H1 map in the actual original core complement.

The full real Frechet derivative of N_bk at the root is the invertible diagonal
map with entries
  Re(corePoint k)*(1+3*root(k)^2/200),
  eps*(d_k*(1+root(k)^2/200)-root(k)/100).
`actual_normal_local_homology` applies the existing proved derivative-to-local
singular-homology theorem to this ACTUAL map. It constructs a positive radius
inside normalDomain and proves that the resulting relative H2 map, composed
with the actual local-neighborhood excision inverse, is localSign(b,k) times
the identity. The signs are (-,-,+,+) for false and (+,+,-,-) for true. Thus this
is a local homology computation, not a determinant declared to be linking.

`localizedDiskClass_eq_origin` maps the actual whole disk relative class to
local homology at each puncture, translates the puncture to zero, and proves
that these four classes have the same normalization. Its explicit homotopy
is q -> q - t*root(k) in C-minus-zero; nonvanishing uses |root(k)|<1.
The common class is defined through the actual contractible-plane connecting
isomorphism applied to the ordinary circle inclusion. It is not defined as a
wanted knot-complement class or assigned an integer.

## Exact remaining composition gap

ZeroFraming is NOT proved. The local H2 identity and class normalization have
not yet been composed with the fixed-radius excision summands in the direct
H1 assembly. Specifically:

1. Identify the k-th excision summand under translation with the k-th
   localization of the whole disk class (the other three summands map to zero),
   and shrink it to the translated ball furnished by actual_normal_local_homology.
2. Through the proved tube factorization, eliminate the longitude map which
   extends over the small ball, and identify the punctured normal disk's radial
   projection with the fixed radius-1/200 meridian. The actual meridian maps at
   different core points are already equal on H1.
3. Derive, rather than assume,
     localContribution b k (localDiskClass c k)
       = localSign b k • Hmap (ClaspHomology.normalMeridian b) c,
   and sum the four actual classes to obtain the literal ZeroFraming proposition.

No theorem in this packet takes this remaining equality or ZeroFraming as an
input. These are a precise relative-excision/naturality and punctured-tube
homology comparison gap, not a remaining numerical sign calculation. Existing
Local/ClosedBall and Local/ClosedBallFiniteSet machinery was inspected for the
normalization step; the actual normalization here uses an explicit homotopy
with the existing integral ULift-Z coefficients and arbitrary source class,
avoiding an unproved coefficient/generator identification.

Final bounded state: seven fresh full sources compile, native all195/std3/safety audit passes. The exact target remains unproved; the two composition comparisons above are pending. This packet is author-complete for independent root review, not canonical acceptance.
