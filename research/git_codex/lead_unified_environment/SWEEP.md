# Accepted theorem integrity sweep

Checked **79 unique roots** in **86 accepted root/environment pairs**. The additional repaired.json sweep checks 60 importable roots. The affected family environments have 4 repeated checks.

Original failing roots number **3**. Remaining failing roots number **0**. New rebuild count is **0**. The repairs reuse the one HornSpatial module rebuilt in follow-up 1 and select the existing matching PositiveGeometry object.

## Original failures and repairs

- `Poincare4D.BlockSpineInstances.blockSpine`
- `Poincare4D.BlockSpineInstances.blockSpineOne`
- `Poincare4D.TopChainTerminal.originalRealizationTerminal_holds`

The blockSpine and blockSpineOne failures occur in the lead AcceptBlockSpine gate environment. That environment resolves PositiveGeometry to the unrelated actual_positive_boundary_twist object. The author environment resolves the matching lead_block_spine object and passes. The local gate repair selects that matching object first. Its committed source is `ea1c9dae8e09f32f4b1b6b41c62c4319d97f02ea:research/git_codex/lead_block_spine/source/PositiveGeometry.lean`, source SHA256 `dbcd388c1b5ae3b580e382938e798f0cae6e05771a5a9360996d00a4d5e2aaca`. The seven missing names and dependency paths are preserved in the structured original results. No module rebuild is required for this path correction.

The terminal failure reaches the four HornSpatial public wrappers. Its family repair reuses `HornRepresentativeExtension`, built from `8a0c2ee64facc063d3d15d3759df5cfedf9bfdbe:stable435/formal/Poincare4D/Freedman/Smoothing/Microbundle/HornRepresentativeExtension.lean`, source SHA256 `80025716e55a33a3366cd7c7018562efff66a757d8a5d58b057504cff68e5900`. This module is already rebuilt and committed in this scope. No additional rebuild is required.

Full object selections, hashes, repaired family paths, and source provenance are in `build/sweep/family-repairs.json` and `build/sweep/positive-geometry-provenance.json`. The four repeated family checks include blockSpineZero, which passed before and after the gate repair.

## Method and coverage

The inventory reads every line beginning ACCEPT in lead_accept/*/build/*.log, every declared *_holds in ideal_*/source and top_chain_terminal/source, the seven specified original-disk roots, and the explicit author-environment blockSpine root. Duplicate roots retain each required accepted environment. Four additional CorrectedPresentation roots appeared in a gate during the run and were included by the second discovery pass. The inventory and evidence file hashes are in `build/sweep/inventory.json`.

walk.lean follows constant references from types and all theorem, definition, and opaque values, including generated auxiliaries. Each visited name must exist. collectAxioms is recorded separately. PASS requires no unknown constant and an axiom result contained in propext, Classical.choice, Quot.sound. The pinned collectAxioms implementation can skip unknown names, so its result cannot replace the walk.

The reusable run_cmd snippet is `closure_walk_gate.lean.txt`. The runner is `sweep.py`. All invocations use capped_lean.py with 240 seconds and 8 GiB RSS. The batches below complete within those caps.

The snippet was exercised on the original terminal environment and rejected its first missing HornSpatial name with exit 1. It passes on repaired.json with exit 0 and visits 91,925 constants. Receipts are `dev/probe/runs/sweep-gate-original-001.json` and `dev/probe/runs/sweep-gate-repaired-001.json`.

## One row per root

Each cell lists checks in the same order. Environment IDs are expanded below. std3 denotes the exact array propext, Classical.choice, Quot.sound. A dash in unknown names means an empty set.

| Root | Environment and phase | Constants visited | Unknown names | collectAxioms | Result |
|---|---|---|---|---|---|
| `Poincare4D.ActualOriginalAccumulatedCapFingerStep.originalAccumulatedCapFingerIterationTarget_holds` | E13 accepted<br>E32 accepted | 87412<br>87412 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.ActualOriginalAccumulatedCapFingerStep.originalAccumulatedCapFingerStepTarget_holds` | E13 accepted<br>E32 accepted | 94999<br>94999 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.ActualOriginalAccumulatedSphereQtMatchedWindow.originalAccumulatedSphereQtMatchedWindowTarget_holds` | E33 accepted | 94649 | — | std3 | PASS |
| `Poincare4D.ActualOriginalCapFingerInitialState.initialEmptyTarget_holds` | E12 accepted<br>E34 accepted | 29135<br>29135 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.ActualOriginalCapFingerInitialState.initialExitTarget_holds` | E12 accepted<br>E34 accepted | 38354<br>38354 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.ActualOriginalCapFingerInitialState.initialLensTarget_holds` | E12 accepted<br>E34 accepted | 41284<br>41284 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.ActualOriginalCapFingerInitialState.initialStateAssemblyTarget_holds` | E12 accepted<br>E34 accepted | 95255<br>95255 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.BlockSpineInstances.blockSpine` | E11 accepted<br>E28 accepted<br>E31 family repair | 39473<br>39517<br>39517 | `Poincare4D.BlockSpineConstruction.corner_eq`, `Poincare4D.BlockSpineConstruction.local_not_negative`, `Poincare4D.BlockSpineConstruction.positive_eq_model`, `Poincare4D.BlockSpineConstruction.positiveModel`, `Poincare4D.BlockSpineConstruction.negative_outside`, `Poincare4D.BlockSpineConstruction.positive_local_iff`, `Poincare4D.BlockSpineConstruction.outside_rim_mem_positive`<br>—<br>— | std3<br>std3<br>std3 | FAIL<br>PASS<br>PASS |
| `Poincare4D.BlockSpineInstances.blockSpineOne` | E11 accepted<br>E31 family repair | 39479<br>39523 | `Poincare4D.BlockSpineConstruction.corner_eq`, `Poincare4D.BlockSpineConstruction.local_not_negative`, `Poincare4D.BlockSpineConstruction.positive_eq_model`, `Poincare4D.BlockSpineConstruction.positiveModel`, `Poincare4D.BlockSpineConstruction.negative_outside`, `Poincare4D.BlockSpineConstruction.positive_local_iff`, `Poincare4D.BlockSpineConstruction.outside_rim_mem_positive`<br>— | std3<br>std3 | FAIL<br>PASS |
| `Poincare4D.BlockSpineInstances.blockSpineZero` | E11 accepted<br>E31 family repair | 39135<br>39135 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.CompactQuotient.compactQuotient_holds` | E08 accepted<br>E29 repaired.json | 17505<br>17505 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.ConeMap.coneMap_holds` | E07 accepted<br>E29 repaired.json | 8517<br>8517 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.CorrectedPresentation.correctedUnionTarget_holds` | E14 accepted | 81149 | — | std3 | PASS |
| `Poincare4D.CorrectedPresentation.quotientEndsTarget_holds` | E14 accepted | 81122 | — | std3 | PASS |
| `Poincare4D.CorrectedPresentation.rootMarkTarget_holds` | E14 accepted | 81093 | — | std3 | PASS |
| `Poincare4D.CorrectedPresentation.topologicalDataTarget_holds` | E14 accepted | 81034 | — | std3 | PASS |
| `Poincare4D.FiniteSpinesAssembly.allNodeSpinesTarget_holds` | E15 accepted | 42843 | — | std3 | PASS |
| `Poincare4D.FiniteSpinesAssembly.coherentSpinesTarget_holds` | E15 accepted | 42921 | — | std3 | PASS |
| `Poincare4D.FiniteSpinesAssembly.finiteSpinesTarget_holds` | E15 accepted | 42851 | — | std3 | PASS |
| `Poincare4D.FiniteSpinesAssembly.generatorPositiveTarget_holds` | E15 accepted | 42418 | — | std3 | PASS |
| `Poincare4D.IdealAdapter.actualIdealRootComparison_holds` | E21 accepted<br>E29 repaired.json | 87582<br>87582 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealAdapter.decompositionAdapter_holds` | E21 accepted<br>E29 repaired.json | 87554<br>87554 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealAdapter.oneStepAdapter_holds` | E21 accepted<br>E29 repaired.json | 22571<br>22571 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealAdapter.treePathDesign_holds` | E21 accepted<br>E29 repaired.json | 20100<br>20100 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealAdapter.treeTubeAdapter_holds` | E21 accepted<br>E29 repaired.json | 87453<br>87453 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.branchWh_holds` | E07 accepted<br>E29 repaired.json | 21571<br>21571 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.diskShrink_holds` | E04 accepted<br>E29 repaired.json | 25391<br>25391 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.idealAssembly_holds` | E07 accepted<br>E29 repaired.json | 35612<br>35612 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.idealCleanTrace_holds` | E01 accepted<br>E29 repaired.json | 20745<br>20745 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.idealCore_holds` | E08 accepted<br>E29 repaired.json | 26712<br>26712 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.idealDiskDisjoint_holds` | E02 accepted<br>E29 repaired.json | 30148<br>30148 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.idealDiskFamily_holds` | E02 accepted<br>E29 repaired.json | 24483<br>24483 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.idealDiskHeights_holds` | E02 accepted<br>E29 repaired.json | 24391<br>24391 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.idealDiskHoles_holds` | E02 accepted<br>E29 repaired.json | 21687<br>21687 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.idealDiskLimit_holds` | E02 accepted<br>E29 repaired.json | 21695<br>21695 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.idealDiskNull_holds` | E08 accepted<br>E29 repaired.json | 33460<br>33460 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.idealDiskSep_holds` | E03 accepted<br>E29 repaired.json | 24491<br>24491 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.idealDiskSpatial_holds` | E02 accepted<br>E29 repaired.json | 20574<br>20574 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.idealDisks_holds` | E02 accepted<br>E29 repaired.json | 31899<br>31899 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.idealHatchPieces_holds` | E05 accepted<br>E29 repaired.json | 20458<br>20458 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.idealHoleCone_holds` | E07 accepted<br>E29 repaired.json | 32362<br>32362 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.idealHoleE_holds` | E07 accepted<br>E29 repaired.json | 35919<br>35919 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.idealHoleM_holds` | E22 accepted<br>E29 repaired.json | 27336<br>27336 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.idealHoles_holds` | E07 accepted<br>E29 repaired.json | 27757<br>27757 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.idealLemma81_holds` | E04 accepted<br>E29 repaired.json | 33966<br>33966 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.idealPathDesign_holds` | E02 accepted<br>E29 repaired.json | 20268<br>20268 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.idealPathTrace_holds` | E05 accepted<br>E29 repaired.json | 20755<br>20755 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.idealPlacement_holds` | E02 accepted<br>E29 repaired.json | 29723<br>29723 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.idealStageShrink_holds` | E06 accepted<br>E29 repaired.json | 23184<br>23184 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.idealStages_holds` | E06 accepted<br>E29 repaired.json | 21501<br>21501 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.idealStepOne_holds` | E06 accepted<br>E29 repaired.json | 25853<br>25853 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.idealStepThree_holds` | E07 accepted<br>E29 repaired.json | 37788<br>37788 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.idealStepTwo_holds` | E08 accepted<br>E29 repaired.json | 35577<br>35577 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.idealWhDisks_holds` | E06 accepted<br>E29 repaired.json | 21784<br>21784 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealDesign.mixedStages_holds` | E04 accepted<br>E29 repaired.json | 21471<br>21471 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealHandleModel.ambientManifold_holds` | E09 accepted<br>E29 repaired.json | 18662<br>18662 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealHandleModel.annularCollarGluing_holds` | E18 accepted<br>E29 repaired.json | 18656<br>18656 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealHandleModel.annularMajorant_holds` | E10 accepted<br>E29 repaired.json | 36225<br>36225 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealHandleModel.annularSaturation_holds` | E20 accepted<br>E29 repaired.json | 21506<br>21506 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealHandleModel.handleQuotientTopology_holds` | E19 accepted<br>E29 repaired.json | 34470<br>34470 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealHandleModel.idealTheorem81ReductionR2_holds` | E25 accepted<br>E29 repaired.json | 21937<br>21937 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealHandleModel.idealTheorem81_holds` | E23 accepted<br>E29 repaired.json | 39406<br>39406 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealHandleModel.majorantTransport_holds` | E18 accepted<br>E29 repaired.json | 12753<br>12753 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealHandleModel.singleFlatCellCompletion_holds` | E16 accepted<br>E29 repaired.json | 30242<br>30242 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealHandleModel.typeIIIFlat_holds` | E17 accepted<br>E29 repaired.json | 28810<br>28810 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealWholeModel.idealAmbientLocalization_holds` | E24 accepted<br>E29 repaired.json | 35781<br>35781 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealWholeModel.idealAmbientRelation_holds` | E24 accepted<br>E29 repaired.json | 21380<br>21380 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.IdealWholeModel.idealCompactAssembly_holds` | E24 accepted<br>E29 repaired.json | 35615<br>35615 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.PieceQuotient.pieceQuotient_holds` | E06 accepted<br>E29 repaired.json | 18492<br>18492 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.PieceSmall.pieceSmall_holds` | E07 accepted<br>E29 repaired.json | 12891<br>12891 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.QuotientChart.quotientChart_holds` | E07 accepted<br>E29 repaired.json | 2798<br>2798 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.QuotientShrink.quotientShrink_holds` | E07 accepted<br>E29 repaired.json | 18442<br>18442 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.RelLevelStages.relLevelPair_holds` | E07 accepted<br>E29 repaired.json | 21527<br>21527 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.RelLevelStages.relLevelStages_holds` | E07 accepted<br>E29 repaired.json | 21535<br>21535 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.RestrictHomeo.restrictHomeo_holds` | E07 accepted<br>E29 repaired.json | 2331<br>2331 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.StarLikeSubtype.starLikeEmbed_holds` | E07 accepted<br>E29 repaired.json | 8850<br>8850 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.StarLikeSubtype.starLikeSubtype_holds` | E08 accepted<br>E29 repaired.json | 8867<br>8867 | —<br>— | std3<br>std3 | PASS<br>PASS |
| `Poincare4D.TopChainTerminal.originalRealizationTerminal_holds` | E27 accepted<br>E29 repaired.json<br>E30 family repair | 91925<br>91925<br>91925 | `PunctureSmoothing.Microbundle.HornSpatial.closedRestrictionPoint`, `PunctureSmoothing.Microbundle.HornSpatial.retargetRepresentativeBase`, `PunctureSmoothing.Microbundle.HornSpatial.exists_closed_restriction_values`, `PunctureSmoothing.Microbundle.HornSpatial.closedRestrictionPoint_section`<br>—<br>— | std3<br>std3<br>std3 | FAIL<br>PASS<br>PASS |
| `Poincare4D.WeakOpenAway.weakOpenAway_holds` | E26 accepted | 2139 | — | std3 | PASS |

## Environment paths

| ID | Configuration |
|---|---|
| E01 | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_clean_trace/environment/environment.json` |
| E02 | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_disk_heights/environment/environment.json` |
| E03 | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_disk_sep/environment/environment.json` |
| E04 | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_lemma81/environment/environment.json` |
| E05 | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_path_design/environment/environment.json` |
| E06 | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_one/environment/environment.json` |
| E07 | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_three/environment/environment.json` |
| E08 | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_two/environment/environment.json` |
| E09 | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept/AcceptAmbientManifold/environment/environment.json` |
| E10 | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept/AcceptAnnularMajorant/environment/environment.json` |
| E11 | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept/AcceptBlockSpine/environment/environment.json` |
| E12 | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept/AcceptCapFingerInitialState/environment/environment.json` |
| E13 | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept/AcceptCapFingerStep/environment/environment.json` |
| E14 | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept/AcceptCorrectedPresentation/environment/environment.json` |
| E15 | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept/AcceptFiniteSpines/environment/environment.json` |
| E16 | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept/AcceptHandleCellCompletion/environment/environment.json` |
| E17 | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept/AcceptHandleFlatCell/environment/environment.json` |
| E18 | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept/AcceptHandleMajorantGluing/environment/environment.json` |
| E19 | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept/AcceptHandleQuotientTopology/environment/environment.json` |
| E20 | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept/AcceptHandleSaturation/environment/environment.json` |
| E21 | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept/AcceptIdealAdapter/environment/environment.json` |
| E22 | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept/AcceptIdealHoleM/environment/environment.json` |
| E23 | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept/AcceptIdealTheorem81/environment/environment.json` |
| E24 | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept/AcceptIdealWholeModel/environment/environment.json` |
| E25 | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept/AcceptTheorem81Assembly/environment/environment.json` |
| E26 | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept/AcceptWeakOpenAway/environment/environment.json` |
| E27 | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_chain_terminal/environment/environment.json` |
| E28 | `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_block_spine/environment/environment.json` |
| E29 | `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_unified_environment/environment/repaired.json` |
| E30 | `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_unified_environment/environment/sweep_repairs/1c2f061a34/environment.json` |
| E31 | `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_unified_environment/environment/sweep_repairs/4a1b3ef784/environment.json` |
| E32 | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_accumulated_cap_finger_step/environment/environment.json` |
| E33 | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_accumulated_sphere_qt_matched_window/environment/environment.json` |
| E34 | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_cap_finger_initial_state/environment/environment.json` |

## Roots unavailable in the existing repaired.json

Their owning objects are absent under that configuration. Each has been checked in its accepted environment. The exact resolver evidence is in `build/sweep/unavailable-in-repaired.json`.

- `Poincare4D.ActualOriginalAccumulatedCapFingerStep.originalAccumulatedCapFingerIterationTarget_holds`
- `Poincare4D.ActualOriginalAccumulatedCapFingerStep.originalAccumulatedCapFingerStepTarget_holds`
- `Poincare4D.ActualOriginalAccumulatedSphereQtMatchedWindow.originalAccumulatedSphereQtMatchedWindowTarget_holds`
- `Poincare4D.ActualOriginalCapFingerInitialState.initialEmptyTarget_holds`
- `Poincare4D.ActualOriginalCapFingerInitialState.initialExitTarget_holds`
- `Poincare4D.ActualOriginalCapFingerInitialState.initialLensTarget_holds`
- `Poincare4D.ActualOriginalCapFingerInitialState.initialStateAssemblyTarget_holds`
- `Poincare4D.BlockSpineInstances.blockSpine`
- `Poincare4D.BlockSpineInstances.blockSpineOne`
- `Poincare4D.BlockSpineInstances.blockSpineZero`
- `Poincare4D.CorrectedPresentation.correctedUnionTarget_holds`
- `Poincare4D.CorrectedPresentation.quotientEndsTarget_holds`
- `Poincare4D.CorrectedPresentation.rootMarkTarget_holds`
- `Poincare4D.CorrectedPresentation.topologicalDataTarget_holds`
- `Poincare4D.FiniteSpinesAssembly.allNodeSpinesTarget_holds`
- `Poincare4D.FiniteSpinesAssembly.coherentSpinesTarget_holds`
- `Poincare4D.FiniteSpinesAssembly.finiteSpinesTarget_holds`
- `Poincare4D.FiniteSpinesAssembly.generatorPositiveTarget_holds`
- `Poincare4D.WeakOpenAway.weakOpenAway_holds`

## Reproduction

Run from this task scope.

```sh
PYTHONDONTWRITEBYTECODE=1 python3 sweep.py --phase all --jobs 2
```

Generated sources, JSON reports and per-invocation watchdog receipts are retained under `build/sweep/` and `dev/probe/runs/sweep-*`. Existing numbered results are reused only when the environment and walk hashes match. The runner regenerates both repaired family overlays.
