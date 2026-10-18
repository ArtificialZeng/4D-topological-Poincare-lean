# Original intrinsic zero framing closed for both signs

The new theorem is

```lean
Poincare4D.ReverseClasp.frozen_zeroFraming (b : Bool) :
  Poincare4D.ClaspSpanning.ZeroFraming b
```

It proves the ORIGINAL frozen proposition, namely that the ORIGINAL reflected
corrected parallel induces the zero integral-H1 map in the complement of the
ORIGINAL `sphereCurve b`, for every actual class in H1(Circle). The original
sphere curve, parallel, complement, reflected `orientedTube`, reverse disk,
local relative classes and `ZeroFraming` definition are unchanged. Both signs
are covered by the single Bool-parametric theorem.

This is an author result. Root owns independent acceptance and integration.
Frozen003 is root/peer accepted; frozen004 is root accepted in its bounded
scope. Frozen005 is now ROOT_ACCEPTED with an independent fresh4/all95 receipt
at `periodic_lift/resume-008/root-acceptance.json`; the same frozen author objects
are reused, with their hashes recorded. Frozen006 is author fresh7/all195,
with independent review pending as last reported. No independent acceptance
of frozen006 or this new007 packet is claimed.

Only resume-007 files were written. All previously completed author sources,
objects, evidence and freezes remain read-only. The supplied official Lean
4.35.0 and native LEAN_PATH are retained, preceded only by fresh own objects
and exact frozen006/005/004/003 prerequisite object prefixes. Model metadata:
gpt-6-astra, ultra. No subagents, external messages/publication, canonical edits,
shared-object writes, or toolchain/dependency/sandbox changes were made.

## Exact local equation, without a wanted-value premise

`ReverseClaspZeroFraming.actual_local_contribution` proves

```lean
localContribution b k (localDiskClass c k) =
  localSign b k • Hmap (ClaspHomology.normalMeridian b) c
```

Its only inputs are b, k and arbitrary c in actual integral H1(Circle). The
proof uses the genuine local singular-H2 action proved in frozen006 and closes
both missing geometric/homological map comparisons. It does not assume a
local contribution value, generator, meridian nonvanishing, link-order symmetry,
linking detection theorem, or Whitehead recognition. Every map below is an
actual continuous map of the original spaces or its induced singular-homology
map.

## Gap 1: actual excision, localization and shrinking

`ReverseClaspLocalization.lean` proves:

* `other_localization_zero`: for j unequal to k, translating the ENTIRE fixed
  j-th puncture ball by minus root(k) lands in C-minus-zero. The literal pair
  map factors through the equal pair (U_j,U_j), whose relative homology is
  proved zero. This eliminates the other three terms of the existing actual
  `diskRelativeClass_sum`.
* `localDiskClass_normalization`: the surviving k-th extracted summand maps
  to the actual `originDiskClass c`, using frozen006's normalization of the
  WHOLE disk class. No identification with an assigned integer is made.
* `root_margin` proves |root(k)| < 999/1000 from the strictly increasing cubic.
  Therefore the fixed radius-1/1000 neighborhood really lies inside the
  original UnitDisk. `localBallHomeomorph` translates that actual subtype to
  the ordinary centered ball. Its actual pair homeomorphism followed by
  actual local-neighborhood excision supplies `localTranslationIso`.
* `small_translation_square` is a literal relative-map composition identity:
  translation after the small inclusion is the ordinary centered-ball
  inclusion. `localDiskClass_from_small` uses this square and the isomorphism
  to identify the fixed excision summand with the push of the actual normalized
  small-ball class supplied by the frozen normal-map calculation.

This discharges the comparison for the separately extracted fixed-radius
summand; it is not merely the earlier whole-disk normalization result.

## Gap 2: actual reflected tube, radial coordinate and longitude

`ReverseClaspTubeHomology.lean` constructs `radialTube b` from the ORIGINAL
`orientedTube b`, with actual parameters (q, a*u), where 0<a<=1/100 and u is on
the original complex unit circle. Its image avoids the SAME core by the
frozen embedding theorem. At a=1/200 the map is literally the frozen
`torusInComplement b`, including its disk reflection.

`radialTube_homology` removes the radius coordinate using the proved integral-H1
product decomposition and contractibility of the actual interval (0,1/100].
This is an induced-map identity, not a numerical winding convention. The
remaining Circle×Circle decomposition uses the same frozen torus and its
normal meridian at core parameter 1. Thus all local meridians land in the
same target H1 map without a generator or nonzero-meridian assertion. The
previous `meridianAt_homology` remains unchanged; the new product calculation
performs the transport within the full actual radial tube directly.

`tubeCoordinates_boundary` proves that the longitude contributes zero on
an actual relative boundary: it extends over the whole small source ball,
and the pair exact sequence says that inclusion kills the connecting class.
The normal component is treated by actual connecting-map naturality. The
phase map composed with the ordinary plane circle inclusion is literally
identity, so `phase_origin_boundary` returns the original arbitrary c, with
no choice of an integer generator.

`ReverseClaspZeroFraming.lean` instantiates these constructions on the small
ball provided by frozen `actual_normal_local_homology`. The longitude is
recovered from the unchanged full `domainParameters`; the normal map is the
actual h from that theorem. `small_punctured_factorization` proves literal
map equality to the original sphere disk on the punctured ball using frozen
`domain_factorization` and the identity norm(h)*phase(h)=h. The disk rotation
and signs are therefore precisely those of the frozen reflected normal
coordinate, with no new orientation convention.

`small_contribution_natural` constructs the relative-map/connecting square
for the shrinking inclusion and the original sphere disk. Substituting the
actual local-H2 action gives `actual_local_contribution`. Finally,
`frozen_parallel_homology_sum` is instantiated and its four actual terms
cancel: (-,-,+,+) for false, (+,+,-,-) for true. The resulting theorem is the
unchanged `ClaspSpanning.ZeroFraming b`.

## Limits and next geometric obligation

There is no remaining premise of the literal ZeroFraming target in this
packet. The proof uses a disk MAP; no embedded spanning disk or Seifert surface
is asserted. No numerical calculation is used as proof, and no determinant
or crossing sum is declared to be linking by definition. The determinant
enters only through frozen006's proved action on actual local singular H2,
now composed through actual excision, pair and tube maps.

This result alone proves neither independent Whitehead recognition nor a
framed ambient relative comparison. In particular, the full generator seam
required by `SingleKinkCancellation.filledToReference` and the retained
corrected torus still need a constructed comparison. The D={z=0} dotted core
and R={w=0} cancellation marking retain their original meanings. Accepted
finitePair and InfiniteCorrected results are unchanged. Casson standardness
and the original topological four-dimensional Poincare formalization remain
incomplete.

## Verification and artifact provenance

`verification.json` and `evidence/final/` record fresh whole-source compilation,
the native all-owned collectAxioms/safety audit including private/generated
names and the auditor itself, actual loader resolution, source/import-header
hashes, full loaded object/cache hashes, binary header-prefix hashes, and
present companion hashes. Companion presence is not a claim that each
companion was loaded. Allowed transitive axioms are exactly propext,
Classical.choice and Quot.sound. No prior declaration is relabelled as newly
compiled or newly independently accepted.

`frozen-before.json` and the final before/after evidence verify all prior files
captured at the start unchanged. `source-sha256.json` records exact new source
hashes. `artifact-sha256.json` freezes authored sources, build/audit machinery,
final evidence and this handoff; live orchestration logs/steering are excluded
from the authored freeze and explicitly listed in its scope file.

Fresh final gate: **four whole sources, 88 owned compiled declarations, 42 private/generated declarations, zero diagnostics, native std3/safety PASS**. The 82 mathematical declarations and all six auditor declarations are included. Actual loader/cache hashing covers 6,974 modules. All 311 captured prior files remain byte-for-byte unchanged. No independent acceptance of this packet or frozen006 is claimed.
