# Integer insertion: actual post-insertion ledger and original-sheet crossings

Actual global insertion supplier: `63303d9cf276cdf1b089cb461c360e2e9720467a` (author ALL62, host sealed).

This packet freezes two genuine successor targets. It contains **no proof** of
those targets. `IntegerLedgerTarget-001` typechecked with official Lean 4.35.0,
zero warnings; the three target definitions print only std3 axioms.

## Original data and avoidance

`retainedIntegerLedgerCrossingTarget` retains the full original A/E/W/F/N/B,
original continuous spheres f/g, original mate/sign/positive-index family P,
original Dold and `SignedFamilyGeometry`, the selected p, both original arc
extension equalities, and the actual identification of g with the whole second
normal sphere. It also retains the user's arbitrary open U containing the
selected original edge midpoint.

These are precisely the existing retained-family inputs of
`ActualPostInsertionSelfpairSpec.retainedSignedPostInsertionTarget`, not a newly
assumed clean neighborhood or successful avoidance certificate.

The actual derivation of second-sheet avoidance is already available:

1. `ActualTwistInsertionDispatch.retainedSignedMidpointTarget` and its proved
   `ActualTwistInsertionDispatch.retainedSignedMidpointTarget_holds` give the original midpoint outside the
   second sphere using the original SignedFamilyGeometry and arc equalities.
2. `ActualTwistIncidenceLedger.other_sheet_closed` (RetainedSignedLedger:44) proves
   that whole original sphere range is closed, from compactness of its source.
3. Set `Ukeep := U ∩ (range (normalSlice Q S b))ᶜ`. It is open and contains the
   original midpoint.
4. Call the already proved
   `ActualIntegerGlobalInsertion.integerGlobalInsertionTarget_holds`
   (IntegerGlobalFinal:72) **once** with Ukeep and this m. Its actual output Ui is
   a subset of Ukeep, so second-sheet avoidance is proved immediately, while its
   original exterior isolation is retained.

No fresh fitting algorithm, common room, common tau, or uniform epsilon across
all m is part of this task. The independent common-witness producer belongs to
another author. This task extends the existing single-m witnesses in place.

Arbitrary original B and arbitrary U alone are insufficient for the whole
second-sheet equality. The above retained original family is not optional.

## Exact produced data

The target retains the actual original room, Ui, tau, epsilon, eta, V/D/Vg and
both existing `multiFittingLaws` and `multiInsertionLaws`. Its map is literally
`multiReplacement room tau epsilon eta D m`; no arbitrary beta is supplied.

It must prove the entire frozen `integerPostInsertionLedger` unchanged:
old self-pair endpoints outside the inserted rectangle; equality on the whole
old complement; exact patch-to-original-baseline collision classification;
selfPairs equality; true ambient old germs at both endpoints; native SELF
transversality; no triples; finite selfPairs; full boundary cleanliness; whole
first-sheet intersection set = old set union the actual finite added source;
old first-sheet avoidance of every new point; whole second-sheet preservation.
Explicit `InjOn` on the whole original frontier is also required. The actual
finite added source is already an output of the retained insertion laws.

A distinct output is `NativeIntegerOriginalSheetCrossings`: for EVERY
`q ∈ addedSource m`, at `z = sourceMap tau epsilon q`, produce the actual equality
with the original sphere at

```
p = room.sphere.chart (time tau epsilon q, epsilon/2)
```

and the native `IsCompl` of the disk derivative range and the original sphere
range, transported using that very point equality. For arbitrary m, q.1 is not
tau and the first sphere coordinate is not generally 1/2. Every actual added
hit has `multiPatch m q = ![q.1,1/2,0,0]`, independently of the sign of m. Do not
substitute the old Bool mirror or old `extraTransverse` formula.

`nativeIntegerSheetCrossingTarget` is the independent bounded derivative leaf:
it accepts only the SAME already produced fitting and insertion laws and proves
all these original-sheet tangent complements. No desired IsCompl or tangent
identification is assumed. This is disk–sheet transversality, **not** the
self-transversality clause of the ledger. No oriented intersection sign is
claimed by either target.

## Small executable proof DAG and exact reuse

L1 — Literal integer patch vs baseline. For arbitrary m and q, prove
`((multiPatch m q) 1 = 0 ∧ (multiPatch m q) 3 = 0) ↔
 multiPatch m q = straightBaseline q`.
Use the actual four-coordinate formula. Setting `p = amplitude q.2`, the first
coordinate equation gives `p*sin(theta)=0`; the fourth gives
`q.2*p*(1-cos(theta))=0`. If q.2=0 the amplitude is zero; otherwise cancel q.2.
Thus the third coordinate is q.2. This is the same short algebra as
ModelBaselineIntersection:33, with angle_m instead of angle; no new full
smooth/rank/injectivity proof is needed.

L2 — Actual old-collar collision. Reuse `original_beta_collar_injective`,
`baselineCoordinate_injective`, `original_source_baselineCoordinate`
(InsidePCollision:33), and original room/baseline source facts. Port only the
Bool-dependent collision lemma to literal multiPatch using L1. Outside the old
sourcePatch, use the actual produced Ui exterior disjointness. This proves the
new exact collision classifier, not an assumed preimage conclusion.

L3 — Same original self-pair ledger. The existing SelfPairLedger:35–115 already
contains the necessary case split: physical compact support lies in the
inserted rectangle; outside it the map is old; inside it the integer patch is
injective by the sealed `integerFrequencyGeometryTarget_holds`. Use L2 for
mixed pairs. Prove exact selfPairs equality and ambient old germs at pair
endpoints. Reuse directly the GENERIC
`nativeSelfTransverse_of_pair_germs` (NativeGenericity:41) and
`no_triples_of_selfPairs` (NativeGenericity:66), and original B.pairs_finite /
B.boundary_clean. No repeated generic lemma implementation.

L4 — Whole two-sheet ledger. On the rectangle use the existing exact
`multi_native_sheet_incidence` and the actual addedSource definition; outside
use old equality. The old baseline meets the first sheet exactly at q.2=0 by
the original room.sheet and affine formula, while every addedSource point has
q.2=1/2. For the second sheet, both old baseline and new patch lie in Ui and Ui
was PRODUCED inside Ukeep. This proves the whole-source equality, not merely
absence near one selected point.

L5 — Native added crossings. Consume the already proved all-integer incidence
output: m≠0, actual q.2=1/2, positive flatTime derivative, actual point formula,
and bijective projected derivative. Reuse the existing generic linear helpers
`range_compl_ker`, `sheetInsert_range`, `isCompl_pushforward`
(ModelComplement:37,50,93), original `original_sheet_range`
(OriginalSheetBridge:37), and `inverse_source_derivative_surjective`
(NativeCrossing:36). Adapt only the angle-dependent scaled model formula and
the actual sphere parameter `(time tau epsilon q, epsilon/2)`. Transport the
actual plateau derivative from IntegerPlateauDerivative:34 with its native
fiber cast; do not add BoundarylessManifold X.

L6 — Raw assembly. Obtain the retained original m insertion once through
Ukeep, then prove L1–L5 on those same witnesses. Expanded raw consumer must keep
this complete original telescope and literal replacement map. Do not claim a
common all-m choice of witnesses or canonical framing from this target.

## Sources and remaining scope

This is a continuation of the existing literal boundary-twist geometric model
and original retained-family Whitney-disk consumer. Source paths/hashes and
accepted insertion evidence are pinned in SOURCE_PINS.json. The new target
only extends that same model's collision and tangent bookkeeping; it does not
assert a separate literature theorem with additional hidden hypotheses.

Whole changed-collar/prescribed-section assembly, actual quotient winding and
relative Euler integer comparison, framing-zero selection, Whitney move,
embedded disks/DET, Casson standardness, 2/3 cancellation/product and final
Poincare remain outside this packet. In particular the Bool RelativeTwistGeometry
cannot be relabeled as an integer-frequency object.
