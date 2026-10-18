# Fixed intrinsic framing target and current proof route

Write scope: resume-005 only. All resume-003/004 sources and evidence are frozen.
Model: gpt-6-astra, ultra. Official Lean 4.35.0, exact recorded native LEAN_PATH
plus this directory's own objects and the exact frozen 003/004 objects-final.

The target is literally `Poincare4D.ClaspSpanning.ZeroFraming b` from frozen
ClaspZeroFraming.lean, for both Boolean signs. It is the zero induced map
`H1(Circle;Z) -> H1(SphereThree \ range(sphereCurve b);Z)` of the frozen
`parallelInComplement b`. Neither the knot, parallel, sphere, nor framing
condition may be redefined. The four-sign sum is not this proposition.

## Component and consumer check

In StandardDottedComplement.carrier (1/2), the removed slice has z=0; its
boundary dotted component is D={(0,w):|w|=1}. The additional cancellation
marking is R={(z,0):|z|=1}. The exact accepted
SingleKinkCancellation.parentComparison_restrictedTube carries the whole
original generator tube to the reference tube around R with angleShift and
the SAME complete normal parameter. SingleKinkCancellation.filledToReference
consumes that equation using DifferentialGeometry.Topology.adjunctionHomeomorph
and the extending diskShift. A future ambient recognition must also carry the
corrected original retained torus to the unchanged independent
IndependentSignedClasp.correctedCandidate, with its framing transported.

The separated (R,candidate) pair is not the intended dotted (D,candidate)
Whitehead pair and creates no contradiction to this literal gluing consumer.
No incompatibility with that consumer is established here. The full generator
seam and retained torus comparison remain missing. Neither finitePair nor
InfiniteCorrected.homeomorph is being treated as a pending hypothesis consumer.

## Available homology and minimal concrete bridge

Read: actual Integral and Homotopy APIs; FirstHomologyProduct; CircleHomologyAction
and CirclePiOneAction; NativeWindingTransport; PolygonComplementHomology;
OpenCoverSphereLinking; MayerVietorisProduct; actual open/disjoint relative
excision; Punctures/DiskExcision. These are actual singular chain/homology
constructions. The PL complement theorem does not identify this analytic
curve with a PL knot or compute its parallel; the open-cover linking API does
not give the required transverse disk-map intersection formula. At the start of the round, the required actual relative class and local images
had not been constructed. The completed excision section below records the
new construction; the oriented meridian evaluation is still absent.

The completed correction bridge calculates in the REAL knot-complement H1:
for the frozen reflected solid torus at normal radius delta=1/200, construct
T_b: Circle x Circle -> CurveComplement b. Its longitude is L_b(q)=T_b(q,1),
and its geometric normal meridian is M_b(u)=T_b(1,u). The proof factors
the frozen parallel through (q,q^c_b), c_b=if b then 2 else -2, then uses
actual H1 product decomposition and the circle power action to prove

  (parallelInComplement b)_* c = (L_b)_* c + c_b • (M_b)_* c

for EVERY actual circle homology class, with no linking, recognition, or
homology-value hypothesis. The actual disk reflection is retained in T_b.
This eliminates a real normal-correction-to-H1 premise; it is not a numerical
winding readout or an assumed linking formula.

To close ZeroFraming by this route one must STILL prove the concrete geometric
relation (L_b)_* c = (-c_b) • (M_b)_* c. That relation will not be assumed as
though it were proved. If the round cannot construct its required relative
cycle/local homology identification, the deliverable will state that exact
remaining obstruction and will not claim ZeroFraming or Casson standardness.

## Cache and independent-review notes

The read reference FirstHomologyProduct source has no .olean in the supplied
native cache. Its product-of-loops/Hurewicz argument is locally ported into
ClaspHomologyProduct using the compiled Poincare4D.HurewiczCompat naturality
and FundamentalGroup.Product; no native dependency is rebuilt or changed.
The port is audited as owned code with exact reference-source provenance.

STEERING's reviewer correction is retained: Re(w)>=3/8 is the CORE bound.
The full corrected tube has Re(w)>=1/3, still greater than 1/4. This does not
change the D/R interpretation or justify modifying frozen004 evidence.

## Completed concrete excision bridge (additional actual consumer)

`ClaspPunctureExcision` proves `disk_hits_parallel_iff`: the exact preimage
of the FROZEN sphereParallel under the FROZEN spanningDisk is range axisP,
not a chosen list assumed complete. Set A = UnitDisk minus range axisP and
B_b = SphereThree minus range(sphereParallel b). The actual disk restricts
to A -> B_b, and its original boundary is the original sphereCurve in B_b.

The four parameter points have pairwise distance >= 1/2. Their radius 1/1000
balls U_k are open and disjoint in UnitDisk, A is open, and (union U_k) union A
is the whole disk. `fourPunctureExcision` instantiates actual disjoint relative
singular excision with every geometric premise proved:

  coproduct_k H2(U_k, U_k intersect A; Z) ~= H2(UnitDisk,A; Z).

Contractibility gives the actual connecting isomorphism H2(UnitDisk,A) -> H1(A).
For c in H1(Circle), `diskRelativeClass c` is its inverse applied to the actual
boundary map's class. `localDiskClass c k` is the k-th actual excision coordinate
of that class; it is NOT defined to be a sign or an integer. Actual pair
inclusions and the actual spanningDisk push it to relative homology of
(SphereThree,B_b), and the actual connecting map gives `localContribution`.
The closed concrete consumer is:

  frozen_core_homology_sum b c :
    Hmap (coreInParallelComplement b) c
      = sum_k localContribution b k (localDiskClass c k).

Only b and c are inputs. Thus the global-to-local assembly for these actual
objects is proved, rather than assumed as an intersection/linking theorem.
This is a relative homology class construction, not yet an explicit bounding
2-chain in the target core complement. Its target is the PARALLEL complement;
ZeroFraming targets the CORE complement. The distinction is deliberate.

## Exact remaining obligations after this bounded producer

The new local contributions have NOT been identified with common meridian
classes having coefficient vector (+,+,-,-) for false and its negative for true.
The frozen determinants alone do not establish this identification. A real
next step is to construct normal coordinates for the actual parallel near each
intersection, transport the actual local disk classes through those pair maps,
and prove their meridian values with consistent orientation. Existing
`LocalDerivativeComparison.exists_ball_relative_homologyMap_eq_derivative`
and its open-partial-homeomorphism determinant-sign theorem are genuine
homology results and were read. They require actual suitable pair maps/local
charts; they do not directly evaluate the codimension-two pair maps above.
The required local normal comparison and transport to a common meridian class
have not been supplied. No assertion is made that the entire library lacks
local degree machinery.

Even cancellation in H1(B_b) would need a proved link-order symmetry/duality
and detection argument before it implied ZeroFraming in the core complement.
Alternatively one can construct a genuine bounding chain for the frozen
parallel in that core complement, or finish the earlier concrete longitude
relation. None of these remaining propositions is assumed in the new proofs.
ZeroFraming, marked relative recognition, and Casson standardness remain open.

Final state: all owned sources and their actual consumers compile, native all-owned audit passes, ZeroFraming remains unproved. Frozen004 is now root accepted in bounded scope per the recorded STEERING update. This resume005 packet is author-complete pending root review.
