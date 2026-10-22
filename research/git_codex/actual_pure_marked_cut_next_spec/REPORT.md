# Pure original marked cut: next geometric producer

## Outcome

The original signed child-line contraction is already proved in **saSet T v**.
The pure marked cut has slope `(1,0)`; the child relation has slope
`±(-eps,1)`. The latter alone does not kill either coordinate generator.
No parent meridian contraction is assumed or newly claimed here.

The incoming-atlas author is constructing an OPEN smooth W inside the SAME
`ThreeStageLowSpineComplement T`, covering the explicit union of:
- existing saSet;
- actual depth-zero parent interiors;
- the original incoming corrected seam with normal norm < normalRadius.

Our task is independent of that atlas/quotient proof: construct the geometric
contractions **into that already specified explicit footprint**, before any
native manifold structure is chosen. This does not assert nullity inside the
smaller old saSet, and does not replace the original quotient or low spine.

Three exact new geometric targets now typecheck. In addition, this packet
actually proves the strictly interior radius path needed for the first target.
The three quotient-valued contraction targets remain OPEN.

## Existing evidence and genuine gap

| Interface | Actual declaration/evidence | Status |
| --- | --- | --- |
| Pure original cut starts in saSet | `originalCutStartsInSeam_holds` | PASS: membership only |
| Original signed child slope in saSet | `interiorChildLineNullity_holds`; author proof `1d78678b6`, gate `da61e95a2` | PASS |
| Full-complement pure w contraction | `DistinguishedTorus.wLoop_null_base`, using old `lemma41_meridian_filling` | PASS in larger codomain only |
| Native smooth incoming atlas | current `actual_explicit_incoming_seam_atlas` original author | IN PROGRESS; not duplicated |
| Strict-interior hole-loop radius path | **new** `interiorHoleRadiiTarget_holds` | PASS, actual Lean proof |
| Original hole-loop contraction in saSet | new `originalHoleNullityInSeamTarget` | MISSING, next executable producer |
| Original corrected-parallel and descended-longitude contractions in explicit incoming footprint | two new raw targets | MISSING, next assembly after hole producer |
| Pure marked cut in the native enlarged W | requires remaining range-controlled parent commutator/meridian construction | OPEN |

The old proof `LongitudeNull.longitudeNull_holds` passes through the literal
`longitudeAt`: at positive SDR time it is in the depth-zero parent block; at
time zero it is the original corrected parallel on the incoming seam. The old
chosen `holeFill` and `pushDisk` have only the full-complement codomain. One
cannot infer a smaller image bound from their opaque existence signatures.
Reconstruct them with the same named field and source pieces in the correct
subtype. This is new geometric range control, not a new algebraic relation.

## Frozen exact targets

Module `PureMarkedCutNextTarget`, namespace
`Poincare4D.ActualPureMarkedCutNextSpec`:

1. `originalHoleNullityInSeamTarget`: for each actual T, v and original label a,
   a continuous H into `saSet T v`, with **literal** time-zero value equal to
   `(ThreeStageMeridian.holeLoop T v a theta).val`, and constant final edge.
2. `originalCorrectedParallelIncomingNullityTarget`: for every original phase
   theta0, a continuous contraction of the literal `correctedParallelLoop T v
   theta0` into `explicitIncomingFootprint T v`.
3. `originalLongitudeIncomingNullityTarget`: for each original 0<s<1, contract
   the literal `longitudeAt T v s theta` into that same explicit footprint.

Only original T and NoTerminalVertices enter. There is no nullity, selected
filling, desired range or atlas input. `incomingVal` forgets the two subtypes to
the original `BlockUnion T`; all endpoint equalities are stated there.

Official `PureMarkedCutNextTarget-003` passed with std3, zero warnings. These are
compiled specifications, not proved target declarations.

## Actual proved geometric supplier

`InteriorHoleRadiiTarget` was frozen and compiled before Core. The proved
`interiorHoleRadiiTarget_holds`, and exact expanded consumer
`interiorHoleRadii_expanded`, give the following literal path.

Let R=portRadius=1/4, n=normalRadius=1/8, mu=meridianRadius=1/16,
f=faceRadius=3/16 and r=7/64, the actual first radius of `innerTorPoint`.

```
b=false:
  (max r (R - 2*(R-r)*t), max mu (mu + 2*(f-mu)*(t-1/2)))
b=true:
  ((1-t)*R + t*f, (1-t)*mu + t*r)
```

It starts at `(R,mu)`. It ends at `(r,f)` for false and `(f,r)` for true.
For every t in [0,1], both radii are positive and at most R; at least one is
**strictly** below n. The true branch is subsequently read through the original
`signedSwap`, so both labels end at the SAME original inner torus `(r,f)`.
The proof covers both signs of plumbing; it changes no angular marks.

This fixes a real range problem in the old path: `rPath false` reaches
`(n,f)`, which is on the physical block boundary, whereas saSet's block pieces
require `blockInterior`. Merely coercing the old hole homotopy into saSet is
not justified. The new path has the required strict inequalities throughout.
The old `shrunkPoint`, `otherField`, `holeExp`, `centrePhase`, and signed angular
identities stay unchanged and must be reused.

## Exact executable geometric DAG for the next author

A. Construct new `holeCoords` from the proved `interiorHoleRadii` and the old
`phaseCoordinate^holeExp * otherField(shrunkPoint)` formula. `norm_otherField`
retains modulus one. The proven radii imply the original CrossR constraints,
nonzero two coordinates, and strict `localInclusion_interior_iff`.
Use `ActualCassonMarkedNullityNextSpec.toSa`, `local_not_core`, and actual
`sheetAmbient`/`signedSwap`; do not assume that the original hole loop is null.

B. Prove the time-zero endpoint is the literal old holeLoop using
`fieldAt_one_split`, `unitAt_holePoint` and `pushOff_eq_sheet`. At time one,
repeat only the actual endpoint computation from `holeHomotopy_one` with
r=7/64: for false, marks `(1,centrePhase)` and k=-eps; for true, marks
`(centrePhase^eps,1)` and k=eps. This is exactly the already-proved original
inner-torus signed child line. Consume `interiorChildLineNullity_holds` and
compose actual homotopies into saSet. This proves target 1.

C. Convert these hole contractions to hole-disk extensions with codomain
saSet, then include into `explicitIncomingFootprint`. Reuse the original
closed cover of the original source disk. For the outer piece, use the SAME
`fieldN` and `jointPush`. If source norm<R, `pushOffInterior_holds` applies
because norm(fieldN)<=mu<n, and original nonzero-field facts give core
avoidance. If source norm=R, the point is an original incoming outer mark;
write it as correctedMark using the inverse markingTwist. Its normal norm
remains mu<n, placing it in the *explicit incoming seam*, not in old saSet.
Paste with exact original boundary formulas. Do not reuse chosen old holeFill
without a new range proof.

D. The original boundaryHomotopy also lies on that same corrected incoming
seam: markingTwist preserves normal norm. Paste with the reconstructed disk,
using the existing actual `holeExp_sum`/`boundary_zero_point` calculation.
This proves target 2, the original corrected parallel, not a parent meridian.

E. The original longitudeAt at SDR time>0 is a parent block INTERIOR by
`ThreeStageMeridian.track_props`, and is in the original complement by
`longitudeAt_mem`. At time zero, `longitudeAt_zero` is the actual incoming
corrected parallel. Thus the original ascentTime homotopy has range in the
explicit footprint. Compose target 2 and obtain target 3.

No part A–E overlaps the author's incoming smooth charts, inverse transitions,
quotient openness or atlas assembly.

## Remaining route to the actual pure cut

After target 3, the old parent tube-meridian / torus-commutator proof still must
be reconstructed WITH RANGE in this same footprint. Its existing generic
path/commutator algebra can be reused once actual geometric maps are given in
this codomain; the old theorem's full-complement output is insufficient.
In particular retain the original based transport square, rather than claiming
free homotopy of generators permits arbitrary cancellation.

Then transport the resulting genuine second-core meridian contraction to the
original **inner** w loop. The old `faceCircle` ends at `(1/8,3/16)`; its final
physical-boundary part also needs a strictly interior radial version ending
at `(7/64,3/16)`. This is a separate actual geometric check, not provided by the
radius path for the hole loops without building the corresponding transport.

Only after a w-loop contraction in the enlarged native W is supplied may one
combine it with the existing child relation using `zLoop_null_of_line` (and
actual inclusion of saSet) to obtain the pure `(1,0)` marked cut there. The
literal old `originalMarkedCutNullityGoal` with codomain saSet remains OPEN;
no claim that it follows from a larger W is made.

## Local literature provenance

Primary source already in the project: H/research/sources/freedman1982.txt,
lines 1273–1311 (printed pp.387–388, Lemma4.1) and 1328–1338 (printed p.388,
Theorem4.2 proof). The latter gives the parent-meridian commutator mechanism
and the role of the null pushoff longitude. The preceding lemma explicitly
uses the zero framing in its handle calculation. Existing source
`MeridianFillingTarget.lean` and `MeridianDisk.lean` bind those claims to this
exact corrected three-stage quotient. Our strict radial interpolation is a
concrete range-control implementation for those existing maps, not a claim
that the paper supplies a Lean-native saSet statement.

## Validation and honest boundaries

Current accepted builds: raw target 003; radii target 001; radii Core 004;
expanded consumer 002; owned audit recorded separately in FINAL_VERIFICATION.
Preserved unsuccessful attempts: one wrapper configuration failure (missing
watchdog key, compiler exit unknown/unaccepted), one unknown #check namespace,
three ordinary continuity-tactic/rational-simplification failures, and one
premature consumer import before the Core object existed. No failed attempt
is counted as a proof and no source includes sorry/admit/new axioms.
No whole-bank rebuild or foreign source edits, no new model dispatch, no push.
