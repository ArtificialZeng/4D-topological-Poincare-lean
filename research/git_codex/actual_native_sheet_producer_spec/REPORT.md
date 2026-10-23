# Native sheet producer: proved leaf and exact remaining interface

Author candidate; original Freedman theorem remains incomplete. This scope is source-driven formalization, with no novel-route or full band-construction claim. Only this scope was written. No dependency was rebuilt, no old-bank census was performed, and no model was started.

## Proved original leaf

`NativeSheetProducerTarget.lean` freezes `originalClearedBoundaryFibersTarget`. `NativeSheetProducerCore.lean` proves `originalClearedBoundaryFibersTarget_holds`; `NativeSheetProducerRaw.lean` exposes the literal original parameter telescope as `actual_original_cleared_boundary_fibers`.

Inputs retain the actual X, both normal-product charts, original A, gammaL/gammaR on CellBoundary 3, E, W, the same ProtectedGenericDisk B, RichBoundaryGeometry, original first-sphere formula, SphereSheetArcConclusion, actual alpha formula on closedBall, and the SAME cleared map's already-produced BoundaryAgreement. No successful fiber uniqueness, upper avoidance, chart, adapted-sheet equation or neighborhood membership conclusion is added as an input. At the assembled clearing output, substitute its actual Bnew for B; this does not assert old B was unchanged throughout the disk.

Outputs for that SAME cleared map:

- IsClosedMap cleared, proved directly from its continuity, compact original CellBoundary 3 and T2 X. The original map remains globally native in X.
- For every t in [0,1] and every original source point x, cleared x = B.beta(planeCoordinates.symm(diam t)) iff x = gammaL t. The endpoints are included and no remote source point is ignored.
- cleared equals originalSphereMap O T a on a source neighborhood of each gammaL t.
- For every t in (0,1), B.beta(planeCoordinates.symm(upper t)) is outside the entire range cleared.

The proof uses B.left and RichBoundaryGeometry's original first-sheet factorization, injectivity of normalSlice_closedEmbedding, the actual roundBoundaryImageTarget_holds, and the two fields of BoundaryAgreement. Upper exclusion is supplied by original_upper_value_avoids, which directly consumes SphereSheetArcConclusion. No sphere source is silently changed to the metric SphereTwo; that upstream formula is transported by the existing explicit cellBoundary3Sphere equivalence in original_upper_value_avoids.

## Dependency table for the actual band consumer

| Needed fact | Actual supplier or remaining obligation | Status |
|---|---|---|
| Full native stationary map is closed | Compact CellBoundary 3 + cleared.continuous + T2 X, in this Core | Proved; never infer Euclidean closedness after erasing an open chart-source subtype |
| Whole lower central fibers and source germs | This Core, SAME cleared, exact original gammaL | Proved; hfull becomes the stationary cleaner's chart-valued hfull only after the source chart and boundary clock are supplied |
| Upper open arc excludes the stationary range | This Core, from SphereSheetArcConclusion and actual BoundaryAgreement | Proved in original lens parameters |
| Stationary source chart | Need an actual PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) complex around the full original gammaL arc, with exact axis clock | Not provided by E/W or free ambient Phi as a record field; precise unproved definition originalStationarySourceChartTarget is in NativeSheetSourceChartSpec.lean |
| Stationary parametrization S and central delta/S identity | Once a source chart exists, require S(u)=cleared(c.symm u) on the true target, and S(real t)=delta(UpperArc.circle t) on an OPEN interval containing [-1,1] | Not discharged by boundary image equality or pointwise closed-interval arc matching |
| D0 zero and sheet equations | NativeStationaryCleanTarget requires D0(z,0)=delta(UpperArc.radial z), and D0(real t,real v*i)=S(t+iv) whenever the central identity holds | Hard adapted-geometry input; WholeBoundaryChart supplies only a zero-section formula and room restrictions |
| Both full four-dimensional corner germs | CircularMovingBand / CircularStationaryBand construct matching germs under their genuine smooth-parametrization, independent-column and signed-endpoint-volume hypotheses | Their actual native/localized hypotheses remain to be supplied; old 2D W.zero/W.one or first-derivative matches are not full 4D germs |
| Original moving patch | BoundaryData requires an IsOpenEmbedding patch from SingularWhitneyMove.Patch eta into the SECOND sphere source and exact second-sphere/normal-collar equality | Not produced by this leaf or by whole-boundary Phi; cannot replace the second sphere with a convenient new map |
| Final stationary iff and collar glue | NativeStationaryCleanTarget plus the separately supplied native open-band gluing, after the above geometry | Downstream consumer, not proved here |

## Source-role and regularity mismatch that must be explicit

The original stationary first sphere is attached along the polynomial-lens LOWER diam t; the original moving second sphere is attached along UPPER upper t. The old Euclidean ActualBoundaryBands API uses movingZero=diameter [-1,1], while stationaryZero is UpperArc.circle([-1,1]). Thus a genuine role-swapping source parameterization is required: reference stationary upper arc to original lower lens arc, reference moving diameter to original upper lens arc, with compatible open and corner formulas. A set-level equality between round and lens boundary images does not supply those formulas. The separate source-chart specification only straightens gammaL on the closed original interval; proving it would still leave the required open-interval S/delta identity and the two-arc role-swapping clock to construct.

The actual roundDiskMap is known smooth away from its finite exceptions/corners. ActualBoundaryBands instead assumes globally smooth Euclidean delta, chi and S. Feeding the unchanged round map into that premise is not justified. Localize the established Euclidean construction through a genuine native chart with verified source/target membership, smooth extensions and exact parameter clocks, then push the resulting local maps back to X. Keep global closed-map cleaning in native X. The arbitrary free Phi can transport already-adapted local geometry, but cannot manufacture it: even rotating only the normal variable in a 4D chart preserves its zero section while changing the sheet equation.

## Exact downstream BoundaryData

The direct consumer is H/research/core_reembedding/FiniteWhitneyCancellation.lean, namespace Poincare4D.CoreReembedding.FiniteWhitneyCancellation, structure BoundaryData S f. Here S must be range cleared and f the original SECOND sphere map. Its stationary field is collar(p,z) in S iff p.val in fixedArc eta and z.val.re=0; its moving field is the exact equality on an open source patch. The f/g names in this scope's original telescope still name the original first/second metric-sphere maps; cleared is a separate explicitly fixed map on CellBoundary 3, so no overloaded g is identified with the second sphere. Interior avoidance and enlarged Base eta source control must also be retained when assembling the final datum. None of these is obtained just by selecting a free Phi.

BoundaryData.exists_move is a singular weak Whitney operation. It does not assert an ambient isotopy, preservation of smooth immersion through that move, an embedded Whitney disk, geometric dual, DET, infinite Casson control or completion of the original theorem.

## Verification status

The frozen Target001 compiled before Core. Core001 failed only because lens_frontier_iff needed its existing CollarFillingInsertion namespace opened; the unchanged mathematical target was then proved by Core002. Raw, specification elaboration, and all-owned standard-axiom/safety audit are recorded in the final VERIFICATION.json. Failed source snapshots and diagnostics are preserved. The source-chart target is a definition only, not a theorem or a discharged producer.

Final recorded verification: Target001, Core002, Raw001, SourceChartSpec002 and Audit001 all exit 0 with zero final warnings. ALL8/private0/generated4/std3/safety passes, including the expressly unproved source-chart definition; this is not a count of eight newly proved theorems. The sole substantive proved leaf and its literal raw alias retain the original cleared map and original source points. One failed Core001 attempt and one successful-but-warning Spec001 attempt are preserved. verify_evidence.py passed source/object/receipt, frozen-target, literal raw, direct source pin and contract checks.
