# Independent mathematical inspection: actual original ZeroFraming

All four frozen targets were read in full, together with the original
ClaspZeroFraming definition and relevant native relative-homology APIs.
Reviewer: gpt-6.1-sol, max; none of these targets was authored by this reviewer.
This is source-level inspection; the separate fresh native gate supplies the
compiled-declaration and axiom evidence. No mathematical source defect was found.

## Target and fixed objects

ClaspZeroFraming.lean:35 defines ZeroFraming b as the vanishing, for EVERY
actual integral H1(Circle) class c, of the actual induced map of the frozen
parallelInComplement b. Its target is the original sphere minus sphereCurve b.
The new theorem ReverseClaspZeroFraming.lean:118 has that exact old proposition
as its result, with only b as input. It does not introduce another ZeroFraming
definition. The final proof introduces the actual arbitrary c and unfolds to
the old degree-1 singular homology map. The independent checker also elaborates
the theorem against that full explicit universally quantified map-zero type.

All core, parallel, reverse disk, punctures, relative classes and tube maps
remain the accepted original objects. The normal disk is radius 1/100; the
frozen normal-circle torus is radius 1/200. The normal conjugation in orientedTube
occurs for both Boolean values. Its corrected parallel exponent remains -2
for false and +2 for true. No ambient comparison defines any of these objects.

## Other summands really vanish

Localization:13 proves relativeMap_zero_of_range by the ACTUAL factorization
(X,A)->(X,X)->(Y,B). The native integralRelativeHomology_univ_subsingleton proves
H_n(X,X)=0 from the original relative cokernel chain complex, using the actual
homeomorphism univ(X)->X. Thus a map whose whole range lies in B induces zero;
there is no assumed homology-value premise.

At Localization:24, puncture separation>=1/2 and the radius 1/1000 neighborhood
prove that the ENTIRE jth puncture ball avoids root k when j is not k.
Consequently translation by -root k maps the entire jth ball to C-minus-zero.
other_localization_zero:39 applies the equal-pair factorization just proved.
This is genuine vanishing of the actual relative map, not an assigned local
integer or a declaration that a nonmatching term should be zero.

localDiskClass_normalization:47 pushes the accepted actual diskRelativeClass_sum
through actual translation. Composition naturality identifies each summand
with its actual localTranslation map. Finite sum_eq_single uses the three
proved zero maps and leaves the kth summand. Only then is the accepted
WHOLE-class localizedDiskClass_eq_origin used. Thus the separately extracted
kth excision class is now normalized to originDiskClass c without taking that
wanted value as input.

## The fixed neighborhood is a full ball, and shrinking commutes

Localization:67 proves |root k|<999/1000 by the actual strictly increasing cubic,
its exact root equation and its endpoint evaluations. The earlier weaker
root interval (-1,1) alone would not have justified translating the full
radius 1/1000 ball; the stronger margin is genuinely proved here. For every z
in the ordinary centered open ball, norm(root k+z)<1, so translated_ball_in_disk
supplies the original UnitDisk subtype condition.

localBallHomeomorph:84 therefore is a true homeomorphism from the fixed ball
in the UnitDisk subtype onto the ENTIRE ordinary centered ball. Its inverse
is root k+z, with the just-proved disk condition; both inverse identities and
continuities are supplied. The pair maps in both directions are proved:
translation is nonzero exactly away from root k, and the other roots cannot
occur in this ball by separation. The pair isomorphism is not asserted from
a generic chart certificate.

localTranslationIso:123 is that actual relative homeomorphism followed by the
native local-neighborhood excision isomorphism. The native homology isomorphism
uses actual open-neighborhood inclusion and proven excision; its hom is the
original inclusion-induced relative map. localTranslationIso_hom:128 proves
that the composite is exactly the original translation map on relative H2.

smallToLocal:140 receives a centered ball contained, after translation, in the
actual normalDomain. That premise is later supplied by the accepted actual
normal-map calculation, with a positive radius. It proves both the disk and
fixed-neighborhood bounds and the pair condition excluding all four punctures.
The new smallDiskClass is the actual neighborhood isomorphism inverse applied
to the actual common originDiskClass c, not to a desired complement value.

small_translation_square:170 is the literal relative-map square
T_k * smallInclusion_* = J_r, because (root k+z)-root k=z pointwise.
localDiskClass_from_small:188 applies the injectivity of the actual T_k
isomorphism. Both sides map to originDiskClass c, one by the square and J_r's
inverse, the other by localDiskClass_normalization. This closes the shrinking
comparison for the EXTRACTED summand. Translation is orientation-preserving
and, more strongly, the displayed composite is literally identity; no new
sign convention or generator has entered.

## Actual radial tube and removal of radius and longitude

TubeHomology:10 uses the nonempty contractible actual interval (0,1/100] of
positive normal radii. radialDisk a u=a*u belongs to the unchanged normal disk
and is nonzero. radialTube_avoids_core:24 follows from the accepted full
orientedTube embedding and its zero-normal core, and constructs an actual map
into the SAME original core complement. The conjugation stays in orientedTube.
At radius 1/200, radialTube_fixed_radius:51 is literally torusInComplement.

radialTube_homology:66 applies the actual integral-H1 product decomposition to
NormalRadii x (Circle x Circle). The radius factor has H1=0 by actual
contractibility in degree1. This leaves the fixed torus map on the two circle
coordinates, for ANY input homology class; radius may vary over the source.
No property of the target H1 group or nonzero meridian is an assumption.

planePhase:77 is the continuous normalization z/norm(z) on C-minus-zero.
planePhase_circle:83 is literally identity on the actual source circle.
phase_origin_boundary:90 combines that equality with the accepted actual
originDiskClass connecting equation, recovering arbitrary c exactly. No integer
generator or winding-to-linking identification is used.

tubeCoordinates:96 takes an actual longitude defined over WHOLE X, an actual
continuous normal map, and proved nonzero/size conditions on A. Its radius is
norm(normal), its normal phase is planePhase(normal), and its radial normal
vector is proved exactly normal in tubeCoordinates_normal:106. Positivity and
the upper normal-disk bound are supplied, not assumed about an absent chart.

tubeCoordinates_boundary:116 uses radialTube_homology and actual Circle x
Circle H1 decomposition on an ACTUAL connecting class. The longitude factors
through A->X because it extends over X. Native relative exactness says inclusion
kills that connecting class, so its longitude image is zero. The proof does
not claim all H1(A) vanishes or extend the whole map into the core complement.
The remaining normal term is identified by actual connecting naturality.
This is an induced-map identity in the original complement, with a common
fixed normal meridian, rather than a numerical linking convention.

## Instantiation, actual normal H2 action and finite cancellation

ZeroFraming:11 and :17 construct the small-ball map into actual normalDomain
and its longitude via the original domainParameters. In particular that
longitude is continuous over the center too: its phase is the nonzero liftBase,
not the undefined phase of the vanishing normal coordinate.
smallSphereMap:21 is the literal reverseDisk after the actual small inclusion.
Its pair condition is proved using the exact old preimage theorem and the
smallToLocal pair map, with target the original CORE complement.

small_punctured_factorization:44 is literal equality of the actual restricted
sphere map to radialTube composed with tubeCoordinates. It uses the accepted
full domain_factorization and norm(h)*phase(h)=h. The normal parameter is the
ACTUAL h supplied by actual_normal_local_homology; its size comes from
normalDomain. All radius, phase, normal reflection and old sphere coordinates
are preserved. No ambient chart/recognition or embedded-disk statement is used.

small_contribution_natural:73 is actual pair-map composition followed by actual
connecting naturality. It relates localContribution of the small inclusion
push to the boundary image of the literal smallSphereMap. Its source class is
an actual relative H2 class, and its target is the same original complement.

actual_local_contribution:98 has ONLY b, k and arbitrary c inputs. It obtains
positive r, domain containment, actual h, pointwise formula, punctured pair
condition and actual local-H2 action from accepted006's closed theorem. That
action applies to originDiskClass c after the same neighborhood inverse used
in smallDiskClass, giving sign(b,k) times originDiskClass c. The proved shrinking
comparison identifies its push with the extracted localDiskClass. The literal
punctured factorization and relative square allow tubeCoordinates_boundary to
apply. Linearity of all actual maps and phase_origin_boundary give
localContribution b k (localDiskClass c k)
  = localSign b k * normalMeridian_* c,
where * denotes integer scalar action. This desired local equation is now a
proved theorem, not a field, definition, premise or supplied certificate.

frozen_zeroFraming:118 rewrites the accepted direct target assembly through
that local equation. The actual finite signs are (-,-,+,+) for false and
(+,+,-,-) for true. Finite summation cancels in any integral module, with the
SAME arbitrary meridian image in each term. No H1=Z, generator, nonvanishing,
link-order symmetry/detection, embedded disk or Seifert-surface assumption is
needed. Both Boolean signs and EVERY original circle class are covered.

The result proves the exact old intrinsic ZeroFraming proposition. It proves
neither Whitehead recognition nor a framed ambient relative comparison,
Casson standardness, or the complete original 4D Poincare formalization.
Author008 relative recognition was not read, imported or credited.
