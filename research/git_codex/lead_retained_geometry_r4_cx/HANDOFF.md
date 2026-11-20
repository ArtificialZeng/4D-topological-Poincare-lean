# LEAD-R16-CX-RETAINED handoff

## T1. R4 statements and consumer inventory

`source/RGXStatements.lean` freezes `RetainedGeometryR4`,
`SourcePlacementR4`, `sourceTheorem51TargetR4`, `CollarLiftR4`,
`collarLiftTargetR4`, `ControlledSBPlacementR4`, and
`controlledSBPlacementTargetR4`. The retained structure duplicates R3's
fields verbatim except for the right-hand side of `regular_eq`. The
placement retains both full-rank smooth embedding fields. R4's `smooth_regular`
uses the off-limit carrier specified by the new equality.

`RGXConsumers.md` records direct reads, structure-internal references,
old R1/R2 uses, and the snapshots and probes. No in-tree proof reads
`regular_eq` or projects `smooth_regular`. The R3 compactness, root,
provenance, and raw placement projection lemmas are ported in
`RGXSanity`. The additional row-8 local collar consumer is ported in
`RGXLocalCollar` as `localCollarTargetR4_holds`, with the same chosen
root chart and exact open/closed restrictions.

## T2. Geometry for the explicit atlas and reduction for the requested record

`retainedGeometryR4_explicit` in `RGXActual` (namespace
`Poincare4D.PlacementContractR4`) constructs the full bundle for
`ActualStableStage.definingData T hT`. It reuses the established
Hausdorff quotient, retained density and root inclusion, the literal
retained chart family, the full off-limit atlas, and the smooth inclusion.

The exact requested `ActualSBDefining.actualSBDefiningData T hT` uses
`ActualSBDefining.certifiedSmoothStage T n`, a `Classical.choice` of
the Nov. 18 stage certificate. By contrast,
`ActualStableStage.definingData` overrides those atlas fields with
`ActualExplicitSeam.smoothStage T n` and the literal exterior transport.
The two records have the same regions, quotient, and finite point maps.
The certified and explicit stage atlas families need a comparison for
the literal T2 contract, whose `finiteCharts` ranges over every chart of
the selected stage atlas.

`retainedGeometryR4_actual_of_compatibility` needs the single open
proposition `CertifiedOffLimitCompatibility hT`, frozen by
`REDUCTION_FREEZE.sha256`. It asserts smooth transitions between
the literal certified charts transported on the known off-limit open
stage domains. The proof constructs both atlas families and verifies the
exact source, value, extension and full-rank fields. The supplier's
existing compatibility theorem quantifies over the explicit seam atlas.
The reduction uses no hypothesis about manifold charts at collapsed ends.

## T3. Conditional legacy adapters and real beta consumer

`SBDefiningData.toR1` preserves the exact region, quotient `q`, positive
frontier, and closed and open attaching maps. Its open input
`RawDefiningComparison D` supplies the old zero-framing and spine data,
raw smooth stages, stage diffeomorphisms, their full root and step
equations, and the ambient smoothness of the original finite models.
R1's `finiteModel` ranges over a different stage carrier. Even at the
homeomorphism level, an R1 model for the same regions would compose
with the inverse R3 finite model to compare the stages, including their
root markings. R3 already records the marked topological comparison
at depth 5 as open in `RawComparisonTargetR3.lean:10–14`.

`SourcePlacementR4.toR2` additionally takes `RawSourceComparison S G₂`
(the defining comparison, raw stage certificates and their atlas read,
a diffeomorphism for the target stage, and marked boundary and both spine
comparisons) and `OffLimitIsIntrinsic S.defining`. The latter is forced
by R2's unchanged constructor when the adapter preserves the regular
set and charts. For the explicit actual carrier, the existing off-limit
inclusion in the intrinsic locus shows that this equality would exclude
half-space charts at all collapsed ends. R4 itself has no such requirement.

`geometricAssociationProducerTargetR4_iff` and
`jointAssociationMeetingProducerTargetR4` connect to the actual
joint-association and meeting signatures. The real consumer theorem
`compact_frontier_singletonR4` invokes the existing beta compact quotient
fiber lemma on the adapted quotient with the original R4 positive frontier.
These adapters require the named bridge inputs above.

## T4. Generic sanity and review

`offLimit_isOpen` in `RGXSanity` proves openness by showing the defining limit
is closed and saturated for the quotient relation.
`retained_subset_offLimit` follows from the original positive
frontier formula. The two `RetainedGeometryR4` corollaries apply these
facts to the literal regular set. `REVIEW_NOTE.md` gives the review checks.

## Lead decision

The interface and explicit-record geometry can enter review as written.
For literal T2, decide whether to make the explicit atlas record the source
supplier or keep the original supplier and prove the frozen compatibility.
For D9, decide whether to migrate the downstream consumers to R4/R3
carriers or prove the legacy comparisons and R2 regularity input.

## Official evidence

Modules were built in the lead's pinned Lean 4.35.0 scope. The
`build/<Module>-001.json` receipts bind the source, environment, log and
object. See `PROGRESS.md` for UTC milestones.

All six official receipts have exit 0 and verified digests.
`RGXAudit` checks 19 exact types, the four R3/R4 constructors, and
293 owned declarations in an 87,217-declaration transitive closure.
The axiom set is `propext`, `Classical.choice`, and `Quot.sound`.
