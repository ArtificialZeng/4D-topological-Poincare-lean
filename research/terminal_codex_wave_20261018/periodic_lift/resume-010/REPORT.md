# Independent review: original intrinsic ZeroFraming, Casson resume-007

**PASS for the exact original ZeroFraming theorem, for both signs.** No
mathematical source defect or hidden wanted-value premise was found. Both
previously missing comparisons are proved by actual maps of the original
pairs, and their composition gives

```lean
Poincare4D.ReverseClasp.frozen_zeroFraming (b : Bool) :
  Poincare4D.ClaspSpanning.ZeroFraming b
```

All four complete frozen sources compiled freshly on official Lean 4.35.0
with zero target diagnostics. Native ownership/collectAxioms/safety inspection
passed all **88 declarations**, including **42 private/generated names** and
the auditor's six declarations. Only `propext`, `Classical.choice` and
`Quot.sound` occur. Root acceptance and canonical integration remain separate.

Reviewer: gpt-6.1-sol, max. The reviewer authored none of the targets. The full
HANDOFF, SPEC, verification, source/artifact manifests and all four whole Lean
sources were read, as were the original ZeroFraming definition and relevant
native APIs. Only resume-010 was written. No agents, mathematical research
skills, external messages, publication, author/canonical/reference edits, or
sandbox/auth/toolchain/dependency/config changes were used. Author008 relative
recognition was not read, imported or credited.

## Exact target and unchanged objects

The definition in frozen `resume-004/ClaspZeroFraming.lean:35` is exactly:

```
forall c : integralSingularHomology 1 Circle,
  integralSingularHomologyMap 1 (parallelInComplement b) c = 0
```

Its target is H1 of the ORIGINAL SphereThree minus the ORIGINAL sphereCurve b.
The existing parallelInComplement contains the ORIGINAL reflected corrected
sphereParallel, with avoidance already proved for the same original curve.
The new theorem neither defines another ZeroFraming nor replaces either curve.
The actual SphereThree is the complex-pair subtype norm(z)^2+norm(w)^2=1.

`ReverseClaspZeroFraming.lean:118` has only b as input. It introduces arbitrary
c from the original definition, changes to the original induced map and proves
its value zero. In addition to source inspection, the independent whole audit
source elaborates this theorem against the FULL explicit forall-b/forall-c
map-zero type; this passes. See [literal-target-check.json](literal-target-check.json).
No generator restriction or nonzero-class premise is hidden by the abbreviation.

## Comparison 1: extracted class, not merely whole-class localization

Source: [ReverseClaspLocalization.lean](../../casson_whitehead_geometry/resume-007/ReverseClaspLocalization.lean).

At line 13, `relativeMap_zero_of_range` factors an actual pair map through
(X,X) whenever its whole range lies in the target subspace. Native
`integralRelativeHomology_univ_subsingleton` proves that equal-pair homology
vanishes using the original cokernel chain complex. At line 24, the accepted
puncture separation>=1/2 proves the ENTIRE jth radius-1/1000 neighborhood avoids
root k for j not k. Thus `other_localization_zero:39` genuinely annihilates the
three other summands after translation by -root k. No local integer is assigned.

`localDiskClass_normalization:47` applies the actual translation map to the
accepted whole-disk finite relative-class sum. Composition naturality identifies
the terms with the actual local translations; the three zero maps isolate the
kth term. Only then is the accepted WHOLE-class origin normalization applied.
This is the missing equality for the separately extracted excision summand,
with only k and arbitrary c inputs.

`root_margin:67` proves the stronger |root k|<999/1000 from the actual cubic's
strict monotonicity and exact level equations. The weaker interior bound alone
would not justify a full radius-1/1000 translation. `translated_ball_in_disk:75`
uses this genuinely proved margin, so `localBallHomeomorph:84` maps the actual
ball in the UnitDisk subtype onto the ENTIRE centered complex ball, with true
inverse root k+z. Both continuous inverse laws and both punctured pair-map
conditions are proved. Separation excludes all other punctures in the inverse
pair condition. No truncated-ball identification is assumed.

`localTranslationIso:123` composes this actual relative homeomorphism with the
actual local-neighborhood excision isomorphism. Its hom is proved exactly the
translation-induced map at line 128. `smallToLocal:140` uses actual normalDomain
containment to construct the small inclusion and its pair condition; that
containment and positive radius are supplied later by the accepted closed
normal-map theorem, not assumed by the final producer.

`small_translation_square:170` proves the actual square T_k * smallInclusion_*
=J_r by the literal equality (root k+z)-root k=z. `smallDiskClass` is J_r inverse
of the actual originDiskClass c. `localDiskClass_from_small:188` applies the
injective actual T_k isomorphism: both sides map to that same origin class.
Thus shrinking and extracted-class identification are proved, with no wanted
class value, integer generator or orientation convention supplied as a field.

## Comparison 2: actual radial tube and relative boundary

Source: [ReverseClaspTubeHomology.lean](../../casson_whitehead_geometry/resume-007/ReverseClaspTubeHomology.lean).

The radius interval at line 10 is the actual nonempty contractible (0,1/100].
`radialTube:37` is built from the unchanged reflected orientedTube at input
(q,a*u). Its image misses the SAME core by the full-tube embedding and the
proved nonzero normal parameter. At line 51 the radius-1/200 restriction is
literally the frozen torusInComplement. The conjugation is retained for BOTH
Boolean signs; the frozen normal disk radius 1/100 and fixed torus radius 1/200
are unchanged. No ambient comparison or new choice of framing is introduced.

`radialTube_homology:66` applies actual integral-H1 product decomposition to
radius x (Circle x Circle). The actual contractible interval has zero H1, so
the radius term disappears for ANY input homology class, even when the radius
varies across the source. Product decomposition on the two circle coordinates
then uses the common actual fixed normal-meridian map. It requires no
H1(complement)=Z, generator or nonzero-meridian theorem.

`planePhase:77` is actual continuous normalization z/norm(z) on C-minus-zero.
Its composition with the actual plane circle is literally identity at line 83.
Together with the actual origin connecting equation, `phase_origin_boundary:90`
returns EVERY original c, with no integer identification.

`tubeCoordinates:96` uses a longitude continuous on WHOLE X and a normal map
continuous on X, with nonzero/normal-disk bounds on A. The polar coordinates
reconstruct the same normal parameter exactly at line 106. In
`tubeCoordinates_boundary:116`, actual relative exactness says inclusion A->X
kills the actual connecting class. Because longitude extends over X, its image
of that connecting class is zero. This does not assume all H1(A)=0 or extend
the entire punctured sphere map into the complement. Actual normal-pair
connecting naturality supplies the remaining normal term.

## Composition and real finite cancellation

Source: [ReverseClaspZeroFraming.lean](../../casson_whitehead_geometry/resume-007/ReverseClaspZeroFraming.lean).

`smallLongitude:17` is recovered from the actual full domainParameters and is
continuous even at the small-ball center: it uses the nonzero liftBase phase,
not the undefined phase of the vanishing normal coordinate. `smallSphereMap:21`
is the literal reverseDisk after the actual small inclusion; its pair condition
is proved in the ORIGINAL CORE complement.

`small_punctured_factorization:44` proves pointwise equality of that actual
restricted sphere map with radialTube composed with tubeCoordinates. It uses
the frozen full domain_factorization and norm(h)*phase(h)=h. The map h is exactly
the actual normalCoordinate map supplied by accepted006. Its nonzero condition
and radius bound are supplied by the actual theorem and normalDomain. All
phase, reflection and original-coordinate conventions are preserved.

`small_contribution_natural:73` proves the actual relative-map composition and
connecting square. `actual_local_contribution:98` obtains the closed accepted
local-H2 action, positive radius, actual h and all geometric conditions. That
action applied after the SAME neighborhood inverse gives sign(b,k) times the
actual originDiskClass c. The shrinking comparison, literal factorization,
relative square, tube boundary formula, linearity and phase normalization then
prove

```
localContribution b k (localDiskClass c k)
  = localSign b k • Hmap (ClaspHomology.normalMeridian b) c.
```

Only b, k and arbitrary c are inputs. This desired equation is now a theorem,
not an assumption or class-definition field. The signs come from accepted006's
proved actual real Frechet derivative action on singular relative H2, rather
than a determinant declared to be linking. Translation squares introduce no
additional sign. The actual patterns are (-,-,+,+) for false and (+,+,-,-) for
true, in the unchanged reflected normal coordinates.

Finally `frozen_zeroFraming:118` consumes the accepted direct original-target
homology sum, substitutes the four actual local contributions, and cancels the
finite signed sum in the same integral module. It requires no meridian
nonvanishing, H1=Z, link-order symmetry/detection, embedded disk, Seifert surface
or recognition. Both signs and ALL original H1 circle classes are covered.
There is no remaining mathematical premise of this stated ZeroFraming result.
Detailed inspection is in [REVIEW_NOTES.md](REVIEW_NOTES.md).

## Fresh native verification and provenance

The successful single gate mechanically reuses accepted resume009/verify.py,
ultimately based on the accepted casson_clasp_intersection_independent gate.
Exact source hashes and the adaptation diff are retained. New resume-010/objects
was initially absent. Each of the four complete frozen sources was compiled
with official Lean 4.35.0 and explicit own -o; every stage exits 0. All four fresh objects
reproduce the author final certified hashes exactly.

| Module | All compiled | Private/generated |
| --- | ---: | ---: |
| ReverseClaspLocalization | 43 | 22 |
| ReverseClaspTubeHomology | 29 | 14 |
| ReverseClaspZeroFraming | 10 | 1 |
| Audit007 | 6 | 5 |
| Total | 88 | 42 |

All 82 mathematical declarations and all six auditor declarations were enumerated
by native owning module, without namespace filtering and with export filtering
disabled. Native collectAxioms inspected every public/private/generated name;
own axioms, unsafe/partial declarations and implemented-by overrides are rejected.
Only the standard three axioms occur. Independent, fresh author-rerun and frozen
author censuses match exactly. The independently compiled command helper owns
zero declarations, checked natively. Complete names, flags and axioms are saved.

The final loader begins with the new own objects, then exactly the accepted:

1. Accepted006 peer `periodic_lift/resume-009/objects`, verification SHA256
   `a820626c3beee309cd8382ffe71980c5f8167afafb5d20784f086a927dbdc906`.
2. Accepted005 peer `periodic_lift/resume-008/objects-fresh2`, verification SHA256
   `a7010b0ac6c4f0c1c7eda86199b209ffb35da790a01eedad1cb9f7b295d302af`.
3. Accepted004 peer `research/parallel_codex/casson_clasp_intersection_independent/objects`,
   verification SHA256 `7b8caf8913c86b84dabf40e3ef80075762763d3111c079813d30969c25498799`.
4. Accepted003 peer `periodic_lift/resume-005/objects`, verification SHA256
   `1b14dfd9d5d6a7a149c17eed6c18b22c2ed0b94a1fb5048fecbf301246907f92`.

Only the original configured native caches follow these prefixes. All four
receipts and exact source/object pairs were validated. Author007/development
objects, author prior research object prefixes and author008 are excluded.
The author's pending006-review label is historical; its actual ROOT_ACCEPTED
independent peer is used here. Prior accepted modules are reused read-only,
not relabelled as newly compiled or newly declaration-audited in this review.

The measured loader is **6,974**, exactly the recursive real-source header
closure, rather than a forced expected count. It contains four fresh targets,
19 accepted research objects, 6,950 previously accepted native objects and one
additional existing configured native module:
`DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeVanishing`.
Relative to accepted006's 6,970, its audit drops and the four new targets plus
this native module enter: 6,970 - 1 + 4 + 1 = 6,974. That module's full source was read.
Its exact source/object/header-prefix/present-companion hashes are recorded;
source and object also match frozen author provenance. All 6,970 reused objects
match frozen author object hashes. This native dependency was reused, not
freshly rebuilt or given a new full dependency declaration census.

All **66,404** fixed input hashes match before/after, covering full actual
sources, selected/resolved objects, present companions, source headers,
configuration, accepted evidence and prior worker artifacts. All 50 fixed
author artifacts and 361 earlier worker artifacts in the preservation scope
remain unchanged. Every author manifest entry matches. Mutable process/events/
steering and final orchestration outputs are explicitly excluded by the
author FREEZE_SCOPE and separately observed; they are not claimed immutable.
STEERING was reread at handoff and remains the stale resume-007 worker assignment;
the later explicit review assignment and resume-010/RESUME.md govern.

## Scope of PASS

This independently verifies the ORIGINAL intrinsic zero-H1-map framing target
for the fixed reflected corrected parallel, both signs, in the original core
complement. It does not prove a geometric linking-symmetry theorem, Whitehead
recognition, framed ambient relative recognition, the generator-seam/retained-torus
comparison, Casson standardness, or the original 4D Poincare formalization.
Author008 recognition is outside this review. Root retains acceptance and integration.

Evidence: [verification.json](verification.json),
[compiled-declarations.json](compiled-declarations.json),
[compiled-declaration-safety-flags.json](compiled-declaration-safety-flags.json),
[literal-target-check.json](literal-target-check.json),
[actual-loader.json](actual-loader.json), [gate.log](gate.log),
[SOURCE_FREEZE.json](SOURCE_FREEZE.json), [hashes-before.json](hashes-before.json),
[hashes-after.json](hashes-after.json),
[native-author-provenance-comparison.json](native-author-provenance-comparison.json),
and [FINAL_REVIEW_FREEZE.json](FINAL_REVIEW_FREEZE.json).
