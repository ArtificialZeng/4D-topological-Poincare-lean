# Resume006: target-oriented disk and actual local homology bridges

**`ClaspSpanning.ZeroFraming b` remains unproved.** This run verifies root's
reverse-disk construction, proves a direct homology assembly in the ORIGINAL
core complement, and continues through actual local singular-H2 sign maps and
normalization of the actual disk class. The remaining gap is the composition
of these results through the local excision and punctured-tube maps. It is not
another missing sign count, and it no longer requires link-order symmetry or
an Alexander-duality/detection theorem.

Only resume006 files were written. All earlier sources, objects, evidence and
freezes remain read-only. Frozen003 has root/peer acceptance; frozen004 has root
acceptance in bounded scope; frozen005 is author-complete95 with independent
review pending as last reported. No new peer/root acceptance of this packet is
claimed. Model metadata is gpt-6-astra, ultra. No subagents, external messages,
publication, canonical edits, toolchain/dependency/sandbox changes, or shared
object writes were made.

## Exact objects and literal consumer

The target remains the frozen proposition

```
forall c : integralSingularHomology 1 Circle,
  integralSingularHomologyMap 1 (parallelInComplement b) c = 0.
```

The core is the unchanged `ClaspSpanning.sphereCurve b`; the parallel is the
unchanged reflected corrected `sphereParallel b`, with its unchanged lift
`parallelInComplement b`. The working space is the original SphereThree minus
that actual core. Neither object, nor the target proposition, is redefined.
The deleted dotted component D={z=0} and cancellation marking R={w=0} retain
their earlier meanings. This run does not identify the independent candidate
with the historical Whitehead diagram.

The new immediate Lean consumer is
`ReverseClasp.frozen_parallel_homology_sum b c`. It expresses the literal
parallel class in the literal core-complement H1 as the sum of four actual
local contributions. All its geometric and excision premises are proved.
It is not a conditional wrapper accepting a wanted linking theorem.

Beyond zero framing, `SingleKinkCancellation.filledToReference` still requires
its full generator seam, and a constructed relative recognition must handle
the retained corrected torus simultaneously. No result here supplies that
ambient comparison. Accepted finitePair and InfiniteCorrected results remain
unchanged; no Casson-standardness or original Poincare-completion claim is made.

## Verified reverse disk and exhaustive punctures

For p=s+it in the original UnitDisk and eps=+1 for false, -1 for true, define

```
rho = 1 + (s^2-t^2)/200
X = rho*s,  Y = rho*t
M = 1/2 + Y/8 + i*eps*(X*Y+s*t/100)/8
G_b(p) = (sqrt(1-|M|^2)*exp(i*(3*pi/2)*X), M).
```

`ReverseClaspDisk.lean` proves |M|<=4/5, actual sphere membership, continuity,
and the literal equality
`reverseDisk b (boundaryPoint q) = sphereParallel b q`.
This is a disk MAP; no embedded-disk or Seifert-surface assertion is made.

`ReverseClaspIntersections.lean` proves the exact coordinate/phase equations
for equality to the SAME core. If t is nonzero, the normal equation gives
`(x-X)*rho=s/100`. The phase equation and its integer period force x-X=0,
then s=0 and x=0. The remaining core-circle equation contradicts
`|t*(1-t^2/200)|<1`. Therefore t=0 and the core parameter is +1 or -1.
The interval bounds exclude all other phase periods.

The cubic L(s)=s+s^3/200 is proved strictly increasing. The four roots are
constructed by the intermediate value theorem and unique choice, with proved
strict interior bounds; no approximate root or root equation is an assumption.

| k | L(root k) | actual core parameter | phase shift d_k |
|---|---:|---:|---:|
| 0 | 1 | 1 | 0 |
| 1 | -1 | -1 | 0 |
| 2 | -1/3 | 1 | 4/3 |
| 3 | 1/3 | -1 | -4/3 |

`disk_hits_core_iff` proves that the complete preimage of the frozen core is
exactly these four punctures. Their root intervals are respectively
(9/10,1), (-1,-9/10), (-1/3,-3/10), and (3/10,1/3); pairwise distances are
proved at least 1/2. Root's relevant disk, intersection and sign algebra was
validated; no flaw was found or silently corrected. The proof uses the actual
normal-coordinate differential below, rather than assuming the paper's
three-dimensional determinant formula.

## Direct target H1 assembly

`ReverseClaspAssembly.lean` instantiates actual disjoint relative excision
with radius-1/1000 balls around these actual roots. Every openness,
disjointness and cover premise is proved. Set A=UnitDisk minus these four
points. The exact preimage theorem constructs the actual pair map

```
(UnitDisk,A) -> (SphereThree,CurveComplement b).
```

The actual disk relative class is obtained from the contractible-disk
connecting isomorphism and the original circle boundary class. Actual excision
supplies `localDiskClass c k`; it is a relative homology class, not an integer.
The actual inclusion, actual reverseDisk push, and actual connecting map
supply `localContribution b k`. The final theorem is

```
Hmap (parallelInComplement b) c
  = sum_k localContribution b k (localDiskClass c k).
```

Only b and c are inputs. This lands directly in the requested target group.

## Actual normal coordinates and common meridians

`ReverseClaspNormalCoordinates.lean` recovers the parameters of the frozen
`orientedTube` from original coordinates. Write x_k=Re(corePoint k),
d_k=x_k-level k, and

```
B_k(z) = (X(z)+d_k) + i*Y(z)
N_bk(z) = (|B_k(z)|-1) + i*eps*(d_k*Y(z)-Re(z)*Im(z)/100).
```

The sign in N_bk is the one required by the frozen normal-disk reflection.
`reverseDisk_in_tube` proves the exact equality at parameters
`(phase(B_k(z)),N_bk(z))` whenever they fit the actual tube. The explicit
`normalDomain` is open, contains the actual root, lies inside the disk and its
radius-1/1000 puncture neighborhood, has B_k nonzero, and has |N_bk|<1/100.
On that domain `domain_factorization` instantiates the equality and
`normalCoordinate_zero_iff` proves that N_bk vanishes only at the puncture.
No desired ambient comparison defines these coordinates.

`meridianAt_homology` proves that the actual radius-1/200 meridians at ALL
core parameters induce the same H1 map in the original core complement.
It uses actual H1 product decomposition on the torus inside the frozen tube.
It assumes neither a meridian generator nor nonvanishing of its class.

## Actual local H2 action and disk-class normalization

`ReverseClaspLocalHomology.lean` proves the full real Frechet derivative of
N_bk at root k. It is the invertible diagonal map with entries

```
a_k = x_k*(1+3*root(k)^2/200)
b_bk = eps*(d_k*(1+root(k)^2/200)-root(k)/100).
```

The determinant and its signs are kernel-proved: (-,-,+,+) for false, and
(+,+,-,-) for true, in the original complex source and the ACTUAL reflected
normal-disk coordinates. These coordinate choices are retained throughout;
the accepted original outward cylindrical frame remains frozen.

The theorem `actual_normal_local_homology` then applies native proved
`exists_ball_relative_homologyMap_eq_derivative` and
`integralRelativeHomologyMap_linearEquiv_eq_det_sign` to this ACTUAL map.
It constructs a positive-radius ball in centered source coordinates, entirely
inside normalDomain, together with the actual restricted normal map h. Its
nonzero pair condition is proved. The theorem proves

```
h_* on relative H2, composed with the actual neighborhood-excision inverse
  = localSign(b,k) times the identity on H2(C,C-minus-zero;Z).
```

This is an actual singular-homology calculation, not a determinant declared to
be geometric linking. It accepts no local-degree or homology-value premise.
The short excision assembly of this local result is specialized from the
read native LocalDerivativeComparison proof and is audited as owned code.

`ReverseClaspClassNormalization.lean` constructs the explicit homotopy
`q -> q - t*root(k)` in C-minus-zero. It stays nonzero because |root(k)|<1.
Naturality of the actual connecting map proves
`localizedDiskClass_eq_origin`: the WHOLE actual disk relative class, localized
at each puncture and translated to zero, has the same normalization. The
common class is defined by the actual plane connecting isomorphism applied to
the ordinary circle inclusion, for arbitrary c in H1(Circle). It is not assigned
a numerical generator or a desired knot-complement value.

This normalization statement is not yet an identification of the separately
extracted excision summand after shrinking. That distinction is the remaining
comparison work, not hidden in a definition.

## Precise remaining proof, without added hypotheses

To finish the literal target, prove the following equality for the actual maps:

```
localContribution b k (localDiskClass c k)
  = localSign b k • Hmap (ClaspHomology.normalMeridian b) c.
```

No new theorem assumes this equality. Two concrete comparisons are still open:

1. Translate and shrink the fixed-radius k-th excision summand to the smaller
   ball supplied by `actual_normal_local_homology`, and identify it with the
   k-th localization of the whole disk class. The other three point summands
   must be shown to map to zero through the actual relative pair maps.
2. Use the proved actual tube factorization to remove the longitude coordinate
   that extends over the small ball, and radially compare its nonzero normal
   coordinate with the fixed radius-1/200 normal meridian. The equality of
   meridian H1 maps at different core points is already proved.

Those commuting relative-homology/excision and punctured-tube diagrams must be
constructed; neither the local sign computation nor class normalization alone
is the missing equality. Once it is proved, the direct assembly has two terms
of each sign and can give ZeroFraming without a link-order symmetry/detection
subproject. This run closes substantial local homological inputs, but does
not claim to have completed that final composition.

## Verification and freeze

`verification.json` and `evidence/final/` record fresh whole-source official
Lean4.35 compilation and native collectAxioms over EVERY owned compiled
public/private/generated declaration, including the auditor itself. The same
native pass rejects any own axiom declaration, unsafe/partial declaration or
implemented-by override. Allowed transitive axioms are exactly propext,
Classical.choice and Quot.sound.

Exact command logs, actual loader resolution, source/import-header hashes,
full loaded-cache hashes and binary-header-prefix hashes, present companion
hashes, and before/after prerequisite hashes are retained. Companion presence
is not a claim every companion was loaded. The final build uses only fresh
own objects-final, frozen005/004/003 objects-final in that order, and the supplied
native LEAN_PATH. Frozen005 remains labelled author-only pending review.
No canonical or frozen module is rebuilt or claimed newly audited.

The final source hashes, artifact freeze and progress metadata are in this
directory. The original topological4D Poincare formalization remains incomplete.

Fresh final verification passed for **195 owned declarations**, including **76 private/generated names** (189 mathematical declarations and six auditor declarations). All seven full sources compiled with zero diagnostics. Native collectAxioms found only the standard three allowed axioms; all native declaration-safety and implemented-by checks passed. Actual loaded-cache/header hashes cover 6,970 modules. All prior directory files captured at the beginning of resume006 remain byte-for-byte unchanged.
