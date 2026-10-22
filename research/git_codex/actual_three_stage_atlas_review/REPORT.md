# Independent scoped review — Claude three-stage atlas CP2/CP3/CP4

**Verdict: PASS for the exact three sealed targets, with the limits below.** No concrete mathematical missing premise, changed source space, circular atlas construction, or false marking identity was found in the reviewed snapshot. This is one milestone assembly/semantics review, not a repeated dependency-bank audit.

Reviewed author snapshot: `ff5806706` (full SHA in REVIEW.json), containing CP2 `34274cce4`, CP3 `9d64260c9`, CP4 `0352b94c3`. Author: Claude. Reviewer: independent Codex subagent, who did not author these four mathematical modules. The author's later work on actual seams is excluded and was not edited or stopped.

## Exact accepted scope

| Interface | Exact existing statement / output | Verdict |
|---|---|---|
| CP2 | `Poincare4D.ThreeStageSmoothAtlas.kinkPlumbing_holds : kinkPlumbingTarget` — every actual `diskChart sign a` is an open embedding, outside/local chart identities, exact left/right `plumbSwap` overlap, distinct-kink disjointness, smooth mutually inverse affine transitions | PASS |
| CP3 | `blockAtlas_holds : blockAtlasTarget` — a genuine native smooth half-space atlas on the subtype `blockInterior sign`, all points interior, actual disk/outside maps retained as partial diffeomorphisms with exact entire sources | PASS |
| CP4 | `depthOneMarkedAtlas_holds : depthOneMarkedAtlasTarget` — for actual T/hT/v, an OPEN subset W of the ORIGINAL three-stage complement containing every non-boundary point of that depth-one block off the spine, smooth/interior, original `innerOpenPoint` equals the marked partial-diffeomorphism value throughout the specified annulus | PASS |
| All-three-stage atlas | `actualSmoothAtlasTarget` on the WHOLE `ThreeStageLowSpineComplement T`, including seams and physical boundary/corners | MISSING — explicitly unclaimed |
| Cap application in the actual working set | Nullhomotopy of the actual marked cut circle in an appropriate smooth working Y | MISSING — CP4 does not supply it |
| Actual geometric Casson-model bridge / framing / DET / original Poincare | Not stated by these targets | OUTSIDE REVIEW; not closed |

`kinkPlumbingTarget` is universally quantified over n and arbitrary sign functions; no successful embedding/atlas/transition is supplied. `blockAtlasTarget` likewise supplies its atlas and chart inverses internally. CP4 uses only the original LevelTree, its original NoTerminalVertices condition, v and original markings; it does not ask for an atlas or cap. Nonvacuity is visible in code: outsideSource_nonempty covers n=0, each labeled disk source contains `(center a,0)`, and for every genuine j the annulus contains `(1,1)` and `markIndex` derives a nonempty off-spine chart. The NoTerminalVertices premise has not been strengthened to an atlas/surgery success assumption.

## CP2: quotient topology and exact overlap

`SmoothAtlasTarget.diskChart` is literally a map into `FiniteKinkPlumbing.Space sign`; this is the original outside-plus-local-patches adjunction, not a type equipped with a replacement Euclidean topology. The piecewise source includes the whole port seam. `KinkCharts.diskChart_le` derives agreement on `dist=portRadius` from original `FiniteKinkPlumbing.port_coherence` and the actual local realization.

Continuity uses the two CLOSED pieces, with their seam equality. Injection is proved from the original quotient's lower/local injection and the fact that a point strictly inside a local patch cannot equal an outside representative. Openness is proved by taking the preimage of the image set in the original adjunction sum: the same local piece has the `diskPoint` inverse preimage; other pieces are empty by source-center separation; the outside preimage is the raw coordinate preimage. Thus no inferred or assumed inverse continuity replaces quotient openness.

`plumbing_overlap` proves both directions of actual chart equality: precisely base displacement `<normalRadius`, followed by the specified signed coordinate swap. It excludes exterior branches using actual quotient coincidence rules. The inverse affine formula is separately proved (`plumbSwap_leftInverse/rightInverse`), and all four sign choices are handled by actual `planeTwist` involutivity. There is no high-dimensional inequality making this four-dimensional interface vacuous.

## CP3: genuine smooth inverse and atlas on original topology

`SmoothFamily` is a useful generic lemma, not a hidden raw success hypothesis: `blockFamily sign` constructs all its fields from actual CP2/old outside charts. Coverage runs over EVERY adjunction representative; no excluded port circle or local-arm portion remains. Cross-chart cases use actual identity, plumbSwap, its inverse, or proved disjointness.

`ambChart` is the genuine open-partial-homeomorphism inverse of these actual open embeddings. `halfChart` changes only the coordinate model through the existing exponential chart `modelChart`; the TopologicalSpace of the original subtype is kept. `transition_eq` derives the coordinate formula `expMap ∘ ambientEquiv ∘ τ ∘ ambientEquiv.symm ∘ logMap` only where the actual chart overlap and model range permit it. Positivity of the normal half-space coordinate is proved on that entire overlap, so the log argument is valid. Reversing chart indices supplies the reverse transition.

`isManifoldOf` derives IsManifold via these actual transitions. `chartDiffeo` proves forward AND inverse ContMDiffOn through `contMDiffOn_iff`; it does not merely provide a topological inverse and label it smooth. Both original source equalities are exported. All points are interior because the exponential half-space coordinate is positive; this is correct on the non-boundary subtype and does not remove physical boundary points from the whole original problem.

## CP4: W is really open, original markings are unchanged

`depthOneSet T v := Subtype.val ⁻¹' (blockIn T 1 v '' blockInterior (T.sign 1 v))` is a subset of the ORIGINAL `ThreeStageLowSpineComplement T` with its existing subspace topology. The immediate supplier `InnerChart.isOpen_blockIn_image` proves quotient openness using actual non-boundary depth-one regions and original corrected seams; it has no assumed atlas. `TorusEmbedding.isEmbedding_blockIn` derives injection/topology from the already established original quotient comparison. The directly named original `InfiniteCorrectedBlockQuotient` defines BlockUnion by EqvGen of the actual edge relation, and constructs its comparison homeomorphism, rather than taking a desired homeomorphism as an input.

The removed spine is the original finite union of depth0/depth1 core images and original attachment-cylinder images, compact and hence closed. `wSrc` is an open restriction off that spine; `wMap` is the original block map followed by actual inclusion into W. Coverage/injection and overlaps descend from the SAME block charts. No global replacement topology or unrelated open four-manifold is used.

`markFwd` uses the actual radial shifts `innerRadius−1`, `faceRadius−1`, exact signs and original right port. `annulus_facts` proves all coordinates nonzero and all shifted radii lie within the actual chart rooms. `markInv_markFwd` and `markFwd_markInv` prove actual inverses; smoothness uses genuine nonzero-coordinate neighborhoods. `markedChart` composes this actual partial equivalence with the existing actual `chartDiffeo`, proving smoothness in both directions and source containment.

Most decisively, `gMap_markFwd` unfolds original `innerOpenPoint`, local realization and actual collarAmbient and proves equality throughout the WHOLE raw annulus, with angles `p_i/‖p_i‖` and radial parameters `‖p_i‖−1`. The original unit torus is retained; the radial slope is1. `markFwd_wSrc` uses the already proved actual innerChart off-spine inclusion to show membership. This is not an assumed marking or a newly chosen equivalent torus.

## Compilation / kernel-evidence checks performed without rerun

The five accepted builds in this snapshot are:

| Module/receipt | Exit | Accepted warnings | Source/snapshot/log binding | Current owned object binding |
|---|---:|---:|---|---|
| SmoothAtlasTarget001 | 0 | 0 | MATCH | MATCH |
| KinkCharts001 | 0 | 0 | MATCH | MATCH |
| BlockAtlas001 | 0 | 0 | MATCH | MATCH |
| MarkedAtlas002 | 0 | 0 | MATCH | MATCH |
| AuditSmoothAtlas003 | 0 | 0 | MATCH | MATCH |

All five receipt commands name the official Lean4.35.0 binary. Every committed source hash equals the corresponding receipt's before/after/snapshot hash; every committed log matches its receipt hash. Only these five current owned .olean files were hashed: each matches its recorded object hash. Current author bytes of the five named modules matched the reviewed Git snapshot at observation time. TARGET_FREEZE.sha256 matches the actual original target. No foreign object/source was rewritten.

`AuditSmoothAtlas003` enumerates **208** owned declarations: SmoothAtlasTarget24 + KinkCharts51 + BlockAtlas65 + MarkedAtlas68; **0 private, 53 internal generated**. It disables exporting while reading the environment, rejects owned axioms, unsafe/partial/implementedBy, and transitively collects axioms for every enumerated declaration. Allowed and observed union is exactly `{propext, Classical.choice, Quot.sound}`. The three main declarations' types are checked against their unchanged literal target constants. Twenty-six directly named original declaration/module origins are checked. This is not a claim that every upstream import's implementation was independently read or rehashed.

The three expanded raw consumers are separately checked for standard axioms and safety; the log prints their axiom lists and exact-consumer pass marker. The ALL208 count is for the four mathematical modules, not a claim that the audit module's own generated declarations are included in that census. The audit explicitly prints that the main whole-atlas target remains OPEN.

Historical `MarkedAtlas001` had **3 warnings, 0 errors**, preserved in its committed receipt/log. Its old source is not mistaken for the clean accepted MarkedAtlas002. No warning history was deleted. This review did not rerun Lean or reproduce the entire dependency bank; SOURCE_EVIDENCE.json records precisely which recorded artifacts and five live owned objects were compared.

## Honest remaining interfaces

The report's scoped open items are consistent with the actual proof: corrected inter-block seams, physical boundary/corner charts, and deeper block placement still need new geometry. In particular the present W is restricted to one depth-one block interior. Existing nullity in the FULL three-stage complement cannot be restricted to W without proof; the cut generator may need depth-two blocks. The author calls its possible non-nullity in W a heuristic, not a proved obstruction, and this review likewise makes no such claim.

The expanded marked-chart consumer supplies the native smooth chart/interiority interface, not the missing working-set nullhomotopy. It also does not, in its own reduced type, repeat all W-coverage fields; those are retained by the full frozen CP4 theorem reviewed above. A valid later cap must choose a sufficiently large smooth working Y and prove its exact cutLoop Nullhomotopic there. No theorem in this snapshot asserts an actual successful cap, sphere surgery, framed disk, DET, arbitrary Casson standardness, handle cancellation or whole Poincare theorem.

The original geometric disk-to-standard-kinky-model bridge investigated in the separate Codex consumer specs remains separate. Passing a model-relative atlas milestone does not establish that geometric bridge.

## Files and independent scope

The author tree was read by `git show ff5806706:…`; only this new reviewer scope was written. All 4 mathematical modules, their frozen targets, the gate and exact raw consumers were read, plus only the directly named original topology/marking/cap signatures listed in READSET.md. This review is an independent source-semantics assessment supported by existing kernel receipts, not an independent fresh build or a human expert certification of the complete Freedman proof. Later active seam edits are outside these pinned bytes.
