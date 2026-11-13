# Placement contract revision 2

LEAD-CX-PLACEMENT-R2, 2026-11-12. Original `poincare_4d_topological` INCOMPLETE. Statements and elementary conditional algebra/topology only; no geometric existence theorem is proved. Revision 1 and all other scopes remain read-only. The independent review was read completely before other work. Semantic/source claims are ARGUED; final official checks are recorded in REPORT.md.

## F1: relative frontier and boundary

Freedman p.393, F:1552–1558 speaks of a pair inside the given six-stage tower and agreement on its full negative face; p.438, F:3364–3379 places a Whitney tower in the sheets' exterior, a manifold with physical boundary, with a prescribed attaching loop and framing. `Set.frontier` depends on the surrounding space. The relative-open negative face is interior to the placed image **in the stage**; it may still be on the frontier in a boundaryless double or whole level. The printed `Fr(K)` retains the negative face as an intrinsic frontier (equivalently in a suitable surrounding double); it is not indiscriminately Lean frontier in an arbitrary ambient with boundary. The two R2 equations translate that pair convention into the stage topology: a separate whole-boundary contact equation, and the positive frontier as the relative stage frontier. We therefore remove both revision-1 ambient equations.

The source output uses only `Stage Q 5`: `boundary_meet` is equality of the placed K's intersection with the old physical boundary and the whole closed root solid torus (rim included); `stage_frontier` is equality of the relative frontier and the image of the positive frontier. Open negative-face points are geometrically required to belong to the retained pair. Closedness and injectivity then show all retained points lie in the relative interior of the placed image. The old root-frontier obstruction has the opposite conclusion in this topology: the root is not in the stage frontier.

The collar's image is not asserted open from a bare embedding. A conditional open-image lemma isolates the missing `IsOpen (range collar)` in the retained space. No invariance-of-domain/neat-collar theorem is silently imported. An ambient convenience lemma uses a named open-map hypothesis for the tower restricted to the complement of its physical boundary. The tower's full closed embedding is retained. No ambient frontier is a field.

## F2: chosen smooth category and certified charts

`SmoothEmbedding4` means ContMDiff infinity, topological IsEmbedding, and injective `mfderiv` at every point, in the explicitly selected half-space structures. The retained pair has an open normal disk and no normal-rim corner. The regular locus is the actual local half-space-chart locus of K. Both placement smoothness clauses use this predicate, with target the chosen smooth finite stage.

Canonical block interiors are certified by `Poincare4D.ThreeStageSmoothAtlas.blockAtlas_holds`, `blockMap`, `blockSrc`, and the partial diffeomorphisms in `BlockAtlas.lean`; the underlying port chart is `diskChart` in `SmoothAtlasTarget.lean`. The older complete physical-interior chart family is `Poincare4D.FiniteOrientationTransitions.chartMap/sourceSet/ChartIndex`; `Poincare4D.FiniteOrientationTransitions.exists_chartMap/union_chartMap_ranges` in the module `Poincare4D.FinitePhysicalInteriorCover` give its exact coverage. `Poincare4D.PlumbingOrientationTransitions.chartMap_overlap_transition` is the signed single-plumbing overlap calculation, and the finite version is `FiniteOrientationTransitions.chartMap_overlap_transition`. New `SmoothStage` requires these actual block-chart maps, transported by the existing `PlacementContract.blockIn`, to be partial diffeomorphisms in its chosen structure, with exact source and value equations.

The three-stage corrected seam atlas (`seamAtlas_holds`, later clauses of the three-stage atlas report) is on an open subset of the corrected `BlockUnion` complement, not definitionally on the raw `Stage Q 5`. It is read as a supplier with its exact carrier, not silently cast to this stage. No seam-corner compatibility field without a certified chart counterpart is invented.

The integration task `CL-ACTUAL-MARKED-SMOOTH-COMPATIBILITY-SPEC` and Claude-Q's report identify concave plumbing corner tori and convex outer rims; seam rims require further rounding. The original boundary parametrizations contain max/min and piecewise radial/phase formulas. **DEVIATION FROM BRIEF (necessary category qualification):** `tower_smooth` is full-rank on the physical interior, with its selected compatible atlas; no full-rank map of the unrounded corner carrier into Euclidean ambient coordinates is demanded. The whole stage still has a chosen rounded half-space structure and the correct physical-boundary set; its boundary/rounding compatibility and source piecewise-smooth realization remain explicit geometric work. Revision-1 finite-exterior smooth-map fields retained via inheritance remain exactly smooth-map obligations in chosen atlases, not new full-rank ambient corner inclusions.

## F3: three separate target families and their choices

The source input uses only finite visible framing/spine/positivity data through the six layers, and a chosen compatible smooth stage. It no longer requires a complete infinitely extendable raw Q or all-node data beyond stage 5. The source output chooses its own infinite tree, defining data, smooth retained geometry, internal embedding, setwise full negative-face agreement, stage boundary/frontier control and four spines. It has no raw retained comparison and no prescribed collar. Coverage of genuine source towers by this finite geometric input, including treatment/reduction of degenerate terminal stages, is not proved here.

`sourceTheorem51Target` is the source-level existential target for this explicitly selected geometric presentation class. `rawModelComparisonTarget S` is the per-output raw comparison obligation (whole retained homeomorphism, full finite/root equations, explicit RootCoordinates and full negative marking). `collarLiftTarget C S` is the per-output lift of the supplied closed collar, using stage-root equations before raw normalization. All are unproved defs.

**DEVIATION FROM BRIEF (choice compatibility):** the last two are parameterized obligations, not assertions that every possible source embedding contains every prescribed closed collar. Such containment is necessary and does not follow from same attaching *region*. `controlledSBPlacement_of_three` transparently states the adapter quantifiers needed for a uniform consumer: a source supplier and raw/collar suppliers for the same chosen output. No universal collar-production theorem is proved or advertised as a consequence of 5.1. The combined record bundles one fixed source output, its raw comparison and its collar lift; there is no reselection of maps within the projection.

### Revision-1 field ledger

| R1 datum | R2 destination |
|---|---|
| BlockSpine, generatorCircle, blockIn, ZeroFramingCalibration, RootCoordinates, ClosedCollar/collarToClosed | Imported and reused unchanged where their full signatures apply. No copied definitions. |
| SixStageGeometry.extendable/all-node framing/spines | Replaced by finite visible GeometricTower data. Full actual model/input-realization remains row 1/2 work. |
| SmoothStage charts/manifold/boundary_eq | Extended in new SmoothStage by exact canonical chart compatibility and an interior structure; finite-exterior smooth obligations use those compatible charts. |
| SixStageGeometry.tower_smooth | SmoothEmbedding4 on physical interior; named rounding/boundary limitation above. |
| tree, defining | Source output; strict relative-interior nesting stays a defining-data field supplied by row 7's geometric presentation. |
| retainedGeometry.hausdorff, retained_dense, endPoint, smooth structures/regular locus | Source retained geometry, plus open attaching membership; no raw-model fields. |
| retainedGeometry.model/model_root/model_finite | RawModelComparison. |
| root/pointwise negative marking | RawModelComparison. Source negative_eq is setwise, as printed; radius normalization is not silently included in bare 5.1. |
| intoTower, embedding, four_spines | Source output. |
| frontier_eq/frontier_boundary | Removed; source stage_frontier and boundary_meet replace them. |
| smooth_retained/smooth_regular | Source SmoothEmbedding4 clauses into the chosen stage. |
| original closedFrame/collarCut/frame equations | Separate input TowerCollar, outside the source theorem. |
| collar, embedding, collar_root, collar_frame, closedCollar, closedCollar_eq, collar_restrict | CollarLift, on the same source output. Stage-root equation is converted to raw normalized coordinates by injectivity and raw comparison in the projection theorem. |

## F4–F6 and proof decomposition

Strict interior nesting is unchanged, not inferred from `ActualTreeRegions.region_nested`. Source presentation/row 7 must supply it. The collar endpoint package is not modified. Our geometric collar lift is not row-10 automorphism extension, normalization or common-quotient recognition; those independently reviewed obligations retain their scope. No F5/F6 correctness claim is upgraded.

DECOMPOSITION.md follows all eight review rows. Existing-type subtargets for the two active leaves are frozen but not proved. A complete row whose faithful geometric signature is missing is marked DESIGN-OPEN with missing definitions; no arbitrary loop, compact set or success predicate is substituted. Consequently no theorem claims that the frozen fragments already imply 5.1. The missing controlled-limit/input-realization implications are named explicitly.
