# Root-requested bounded actual-supplier semantic closure

Date: 2026-10-21T00:09:38.827982+00:00. This is a separate amendment requested by root after the frozen bicollar review. The existing `REPORT.md` and all mathematical sources remain untouched. No compilation, Git operation, proof change, hash census, Engine/UI access, or broad project audit was performed.

## Disposition: PASS at the exact actual bicollar L2 scope

The first report read the DS158/159 and final consumer sources but treated the opposite fixed-model atlas and local marked supplier as previously supplied interfaces. This amendment independently inspects those intervening source proofs, rather than merely trusting their signatures. It covers exactly the requested new scopes associated by root with atlas `14bac81d5`, marked supplier `e01a9d8c4`, and regularity `0522fa374`; commit bindings are root-provided, not independently re-queried here.

### 1. Opposite pair atlas: reflected cut and physical clock

Read both `actual_opposite_physical_pair_atlas/source/OppositePairChart.lean` and `ActualOppositePhysicalPairAtlas.lean`, against the accepted original full-atlas interface, `changeSource`, and the original local real-normal interior lemma.

* `mem_closure_compl_iff` is an actual deduction: closure(A complement) = complement(interior A), while the accepted local chart lemma identifies interior A with first normal < 0 on the genuine open source. Therefore opposite-side membership is first normal >= 0. No frontier regularity or desired outside atlas is inserted into this implication.
* `negFirst` negates only the real normal and is its own inverse. The source change is explicitly phi composed with the inverse homeomorphism. Thus the opposite cut reads 0 <= -normal, equivalent to normal <= 0, with the correct sign. The target is exactly the old target; the original ambient frontier point x stays in it.
* For physical boundary charts, `negBoundaryFirst` changes ((r,y),z) to ((-r,y),z). Both the entire transverse vector and the independent physical halfline coordinate z are literally unchanged. The `prodAssoc` used in `oppositeBoundaryChart_cut` merely regroups coordinates to apply the real-normal interior lemma; its temporary z = (-r,(y,z)) has precisely the required old-source membership. Neither the physical halfline nor the model cut is swapped.
* The actual atlas sets D := F.stage(n+1), Q := physicalRefinement D and consumes the accepted original full physical frontier atlas for that same D/Q. DS158's exact opposite-frontier equality transfers x, then the three original cases are reflected without changing targets, original F/n, bottom/top sets, or any transverse reading. Bottom/top membership iff physical clock = 0 and opposite-end nonmembership are inherited on the complete reflected source. In particular, this is not a new independent finite-stage family.

### 2. Actual local opposite marked collar patch

Read `actual_opposite_closed_collar_data/source/ActualOppositeClosedCollarData.lean` against the accepted `MarkedClosedCollarPatch` proof/interface, not just its theorem name.

* The input point remains the literal x : frontier(oppositePhysicalTail F n). The proved frontier equality is used only to establish that this same ambient x belongs to the same `actualBand F n`; openness of that very band is supplied internally. No alternative ambient neighborhood or shifted family/index is selected.
* The local `finish` calls `exists_two_marked_closed_patch_at_frontier` with this same x, opposite side, actual closedness proof, same band and its actual x-membership. Its two spatial markers are the literal ranges of bottom and top.
* In the bottom and top chart cases, `Homeomorph.prodAssoc` moves the unchanged physical halfline into the transverse Y factor so that the collar's real normal remains first. The physical marker set in Y is exactly physical halfline = 0; the other marker is empty because the chart avoids the other physical end. The interior case uses the two empty marker sets because its full source avoids both ends.
* The accepted generic marked-patch proof constructs one controlled band and one `ClosedCollarPatch`; its two-marker specialization uses the Bool-indexed marker family on that same d. The actual supplier forwards both resulting iff laws on the whole closed collar product. It does not choose one patch for bottom and another for top, and it does not infer preservation only at the center.
* The frontier inclusion has its literal ambient base value, and the generic construction transports its center back to this exact x. The subsequent finite/extracted collar clocks therefore retain their already reviewed zero-section meaning. There is no physical-clock/collar-clock conflation.

### 3. Closed-side regularity used by DS158

Read all of `collared_side_regular_closed/source/CollaredSideRegularClosed.lean`.

* `positiveClock n = (1/2)/(n+1)` is strictly between 0 and 1 and tends to the literal half-collar zero. For each fixed original b : frontier A, positive-time collar points are in A by their codomain and are not in frontier A by the supplied exact boundary iff clock = 0.
* Membership in A together with failure of interior membership would imply frontier membership. Hence every positive-time point is in the ambient interior of A. Continuity and the same-point zero law make this sequence converge to the original ambient b. Therefore frontier A is contained in closure(interior A). This does not require an ambient-open image or injectivity assumption; their absence is mathematically legitimate because the exact positive-time boundary exclusion already provides the needed approaching sequence.
* Closedness of A supplies closure(interior A) subset A; each x in A is either interior or frontier, giving the reverse inclusion. Thus regular closedness is genuinely proved. Rewriting closure-complement, frontier-complement, interior-interior and the proved closure(interior A)=A then gives frontier(closure(A complement))=frontier A with the correct orientation.
* This module imports only Mathlib and contains no dependency on the later outside atlas/collar. DS158 supplies the actual inside collar to it. The new dependency path is regularity + actual inside collar -> DS158 same frontier -> actual opposite atlas -> actual marked local patch -> DS159 finite cover -> outside finite construction -> final bicollar. The inspected path has no return edge or use of the final bicollar to establish its own outside supplier.

## Final scope boundary

No concrete semantic defect was found in these three new supplier layers. Combined with the earlier exact consumer audit, the reviewed source chain supplies the actual protected ambient bicollar at its displayed type, in the existing smooth-manifold/OriginalRealization and same F/n context. The actual-supplier premise of the earlier conditional consumer is discharged by construction, not by renaming it as a hypothesis.

This PASS does not prove smoothing, ambient isotopy/exchange, Whitney disks or moves, DET, geometric handle cancellation, a global product structure, or full four-dimensional topological Poincare. It changes no completion percentages. Original frozen `REPORT.md` is unchanged; this separate addendum is now frozen for root integration.
