# Resume 005: bounded homological bridges on the frozen signed clasp

**The actual `ClaspSpanning.ZeroFraming b` target remains unproved.** This round
constructs and consumes actual integral singular-homology maps for the frozen
curve, reflected corrected parallel, tube, and spanning disk. It supplies two
concrete identities, with no linking, recognition, or desired homology-value
premise. It does not claim a bounding chain, framed recognition, Casson
standardness, or completion of the original 4D Poincare formalization.

Only resume-005 files were written. All earlier sources and author evidence
remain frozen. Model metadata: gpt-6-astra, ultra. Root retains acceptance and
integration; no child agents, publication, shared object writes, toolchain or
dependency changes were made.

## Literal target and component convention

The target is exactly the frozen `ClaspZeroFraming.lean` proposition:

```
forall c : integralSingularHomology 1 Circle,
  integralSingularHomologyMap 1 (parallelInComplement b) c = 0
```

Its target group is integral H1 of the ORIGINAL SphereThree minus the frozen
`sphereCurve b`. Neither the curve nor parallel was changed or defined by a
comparison image. Both Boolean signs are handled universally.

The source-level convention check distinguishes D={(0,w):|w|=1}, boundary of
the deleted slice, from R={(z,0):|z|=1}, the cancellation marking. The original
`StandardDottedComplement.carrier` removes a neighborhood in the first
coordinate, and `StandardKirbyReference.dottedCircle` is D. Its `core` is R.
The separated (R,candidate) pair does not contradict the intended dotted
(D,candidate) diagram. The two annular crossings alone still do not identify
the latter historical Whitehead pair. No new incompatibility with the actual
marked gluing consumer is established.

The literal accepted consumer is `SingleKinkCancellation.filledToReference`,
using `adjunctionHomeomorph` and `parentComparison_restrictedTube` on EVERY
angle and complete normal disk parameter. The constructed seam is
`parentComparison(restrictedTube(theta,v)) = referenceTube(angleShift(theta),v)`;
`diskShift` extends the boundary shift. A future constructed recognition must
also transport the retained corrected torus with its preferred longitude.
Nothing in this packet constructs that simultaneous ambient comparison.
`finitePair` and `InfiniteCorrected` are already closed results and are not
presented as hypothesis consumers for this packet.

STEERING's correction is retained: Re(w)>=3/8 is the candidate CORE bound;
the full corrected tube has Re(w)>=1/3, still above 1/4. Frozen004 evidence
was not rewritten to apply this correction.

## Actual correction law in the core complement

`ClaspHomologyProduct.lean` derives H1 product decomposition from actual product
loops and Hurewicz naturality/surjectivity, then proves the H1 effects of circle
multiplication, squaring, inversion, and the two signed powers. The product
argument is a port of the targeted native `FirstHomologyProduct` source, whose
object is absent from the supplied cache; its proof is compiled and audited as
owned code. No native source or dependency was rebuilt.

`ClaspComplementHomology.lean` constructs the actual radius-1/200 torus

```
T_b(q,u) = orientedTube b (q, u/200)
```

in the frozen curve's complement. Avoidance follows from the frozen full-tube
embedding and the nonzero radius. The disk reflection remains in
`orientedTube`; it is not undone by a framing convention. Let
`L_b(q)=T_b(q,1)` and `M_b(u)=T_b(1,u)`. Literal equality factors the frozen
parallel through `(q,q^c_b)`, where c_b=-2 for false and +2 for true.
The closed theorem `frozen_parallel_homology b c` proves

```
P_b* c = L_b* c + c_b • M_b* c
```

in the actual core-complement H1, for every actual circle class c. This removes
the normal-correction-to-homology premise; the integer is proved to act on the
actual map, not declared to be a geometric linking number. The theorem
`zeroFraming_iff_longitude_relation` records the exact remaining relation
`L_b* c = -c_b • M_b* c`. That equivalence is not claimed as a proof of either
side, and is not the claimed main producer.

## Actual excision and its frozen disk/core/parallel consumer

`ClaspPunctureExcision.lean` proves the complete preimage identity

```
(spanningDisk b)^-1(range(sphereParallel b)) = range(axisP).
```

It uses the frozen exhaustive intersection equivalence. The actual four disk
points are -197/600, 197/600, i*199/200, and -i*199/200. Their pairwise distances
are proved at least 1/2. The four radius-1/1000 neighborhoods U_k in the original
closed disk are proved open and disjoint, and cover all omitted points. The
complement A of those four points is open. This discharges ALL premises of the
existing disjoint relative singular-homology excision theorem, producing

```
coproduct_k H2(U_k, U_k intersect A; Z) ~= H2(UnitDisk,A; Z).
```

The disk is contractible. Its actual relative connecting isomorphism defines
`diskRelativeClass c` from the original boundary class. Actual excision and the
concrete ModuleCat coproduct give four classes `localDiskClass c k`. These are
actual relative homology classes, not assigned integers or signs.

For B_b = SphereThree minus range(sphereParallel b), the exact preimage theorem
constructs the pair map `(UnitDisk,A) -> (SphereThree,B_b)` using the frozen
disk. Each `localContribution b k` is the actual local pair inclusion, followed
by that actual disk map on relative homology, followed by the actual connecting
map. The final closed consumer `frozen_core_homology_sum b c` proves

```
(coreInParallelComplement b)* c
  = sum_k localContribution b k (localDiskClass c k).
```

Its only inputs are b and c. The proof derives the sum from actual excision,
finite coproduct assembly, connecting-map naturality, and the literal frozen
disk-boundary identity. It eliminates a real global-to-local homology premise
for the actual disk/core/parallel. The disk is not assumed embedded. This is a
relative-class construction; no explicit integral bounding 2-chain in the
CORE complement has been constructed.

## Precise next obstruction

The four local contributions are not yet evaluated as signed copies of one
common oriented meridian class. The intended coefficients are (+,+,-,-) for
false and their negatives for true, but the frozen determinant calculation is
not itself such a homology evaluation. No theorem here identifies these data.

There IS relevant existing machinery:
`LocalDerivativeComparison.exists_ball_relative_homologyMap_eq_derivative`
and `integralLocalHomologyOpenPartialHomeomorphIso_translation_eq_det_sign`
prove actual local homology comparisons. Their applicability requires actual
local pair maps/normal charts and the appropriate homology transports.
Constructing those for this parallel at the four fixed intersection points,
and identifying all transported meridians in the common complement, remains
unproved. The native `LocalOrientation` and `TriangleLocalDegree` sources were
also read; neither is silently used as a theorem evaluating our actual
codimension-two pair maps.

Even proving that the displayed sum vanishes yields a class in the PARALLEL
complement. `ZeroFraming` asks for the parallel class in the CORE complement.
A proved link-order symmetry/duality with the needed detection, or a direct
bounding chain in the core complement, is still required. The alternative
raw-longitude relation above also remains unproved. These are pending
obligations, not extra assumptions of the delivered identities.

## Verification and provenance

`verification.json` records fresh whole-source official Lean 4.35 compilation
and native `collectAxioms` for every owned compiled declaration, including
private/generated names and the auditor itself. The native auditor also
rejects every owned axiom declaration, unsafe/partial declaration, or
implemented-by override. Allowed transitive axioms are only `propext`,
`Classical.choice`, and `Quot.sound`.

`evidence/final/` contains exact commands/logs, the actual loader, all audited
names, source/import-header hashes, full loaded-cache object hashes and their
binary-header-prefix hashes, and hashes of present companion files. Presence
of a companion is not a claim that it was loaded. Own sources are rebuilt into
`objects-final`; development objects are excluded from the final LEAN_PATH.
Only the precise frozen 004/003 objects-final prefixes precede the supplied
native path. Frozen source/object and author-evidence hashes are checked
before/after. The accepted native/frozen dependencies are reused read-only;
this is not a fresh audit of every declaration in those dependencies.

The original 4D Poincare theorem remains incomplete. This packet is a bounded
author result for root's independent review, not canonical acceptance.

Fresh verification passed: **95 owned compiled declarations**, including **31 private/generated names** (89 mathematical declarations plus six auditor declarations). All four full sources compiled with zero diagnostics. Actual loader resolution and hashes cover 6,952 imported modules. The native audit rejected no declaration and found only the permitted standard three axioms.

During this round, root accepted frozen resume-004 in bounded scope; the exact acceptance record and its SHA256 are recorded in `evidence/final/frozen004-root-acceptance-observation.json`. This does not assert root acceptance of resume-005.
