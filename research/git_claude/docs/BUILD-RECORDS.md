# Build records (milestone policy, docs/MILESTONE_VALIDATION.md)

## 2026-10-18 UTC — LocalLevelUnclasp.lean (Theorem 7.4 Addendum D for level-type stages)

- Source: `research/git_claude/shrinking/LocalLevelUnclasp.lean` (432 lines, sha256 prefix `153489cb05cdd18b`), on top of
  LevelUnclasp (CL-003-LEVELUNCLASP `8b768b45`, submitted).
- Command: author compile with the pinned toolchain and caches (`leancheck.sh`, same LEAN_PATH policy as
  `tools/lean_check.py`): exit 0, zero errors, zero warnings. Axiom check (`#print axioms`):
  `shrinksInside_of_localLevelStages`, `shrinksInside_of_chartedTubeMove`, `nearHomeomorphism_of_standardLevelStages`,
  `exists_levelMove` depend only on `propext`, `Classical.choice`, `Quot.sound`.
- Theorems: `shrinksInside_of_chartedTubeMove` (stage criterion for any charted tube with a box move);
  `bHook_refined_of_mem_levelTube`; `localBump`, `localTwist`, `localTube`, `boxNorm_localTwist_localLift_le` (the
  moved local tube avoids the arc (-23/64, -9/64) and fits in the box of norm ≤ locR₀ < 1); `localMove`,
  `exists_localMove_le_half`; `shrinksInside_of_localLevelStages` (stages whose next components lie in charted
  `localTube`s shrink).
- Unresolved premises: the stage charts (the design datum, interface in THEOREM81-MODEL.md); the disk-fixing (relative)
  version for Lemma 8.1 is next. Pending review: LEVELCRIT, LEVELMOVES, LEVELUNCLASP, ASSEMBLY81 (unreviewed).

## 2026-10-18 UTC — LocalLevelRelUnclasp.lean (Lemma 8.1 for level-type stages)

- Source: `research/git_claude/shrinking/LocalLevelRelUnclasp.lean` (806 lines, sha256 prefix `188413001144d608`). Dependencies:
  LocalLevelUnclasp (`85e34396`), LevelUnclasp (CL-003-LEVELUNCLASP `8b768b45`), CircleContraction/FibreContraction
  (CL-003-CONTRACT, merged).
- Command: author compile (`leancheck.sh`): exit 0, zero errors, zero warnings. `#print axioms`: `exists_localRel`,
  `shrinksInside_rel_of_localLevelStages` depend only on `propext`, `Classical.choice`, `Quot.sound`.
- Theorems: `isCompact_levelLoop`, `isCompact_levelTube`, `isCompact_localTube`; configuration `relPlane`
  (`θ = locθ₀`, `y₁ = cz = -1/64`), `Dz`, `shiftMap`, `relLocalTube`; `norm_sub_lq_le_of_mem_relLocalTube_of_mem_relPlane`
  (the plane meets the child only in the first strand's meridional disk); `moved_relLocalTube_bounds`; `exists_deltaZ`;
  the contractions `relZH₁`, `relZH₂Iter`; `exists_localRel` (disk-fixing local unclasping: fixes `relPlane`, carries the
  child within `s` of `Dz`); `shrinksInside_rel_of_localLevelStages` (relative stage criterion with the stage chosen
  before the precision; hypothesis `hthin`: charted `Dz` small at deep stages).
- Unresolved premises: the design's charts (straightened threading disks, children as `relLocalTube`), i.e. the design
  datum; not yet a theorem about Freedman's actual `Wh`/disks.

## 2026-10-19 UTC — TubeCharts.lean (explicit tube charts with explicit inverses)

- Source: `research/git_claude/shrinking/TubeCharts.lean` (683 lines, sha256 prefix `3f74077b089a5a7c`). Dependency: LevelLoop
  (part of CL-003-LEVELUNCLASP `8b768b45`).
- Command: author compile (`leancheck.sh`): exit 0, zero errors, zero warnings. `#print axioms`:
  `GraphTubeData.chart`, `PolarData.chart` and both `right_inv''` depend only on `propext`, `Classical.choice`,
  `Quot.sound`.
- Theorems: cross-section frames `frameMap`/`frameInv` (isometries, continuous, mutually inverse);
  `GraphTubeData.chart`: open partial homeomorphism for the tube around a graph `t ↦ (u₀ + λt, w_c t)` with
  cross-sections in `{θ = const}`; `PolarData.chart`: open partial homeomorphism for a polar piece (centre `(θc, wc)`,
  circle direction scaled by `ε`, angle range below `2π`), inverse through `Complex.arg` on the slit plane. Purpose:
  Mathlib has no invariance of domain, so the stage charts of the concrete Whitehead decomposition need explicit
  inverses; with `|ε|` small one polar piece is a whole flattened hook.
- Unresolved premises: the six pieces of the standard Whitehead tube, the four wall junctions, the gluing and the
  image/plane conditions (next); then the 4D self-similar stage chart.

## 2026-10-19 UTC — TubeGlue, WhiteheadTube, WhiteheadStages (concrete Whitehead stages with explicit charts)

- Sources: `research/git_claude/shrinking/TubeGlue.lean` (200 lines, sha256 prefix `f0573b0c7df83424`),
  `WhiteheadTube.lean` (1972 lines, `4c9bfc42d7c50d06`), `WhiteheadStages.lean` (358 lines, `d3f19359febd9f9e`).
  Dependencies: TubeCharts (`692c14ca`), LocalLevelRelUnclasp (`8afb188a`), LocalLevelUnclasp (`85e34396`), LevelLoop
  (part of CL-003-LEVELUNCLASP `8b768b45`).
- Command: author compile of each file (`leancheck.sh`, pinned toolchain and caches): exit 0, zero errors, zero
  warnings. `#print axioms`: `tubeChart`, `mem_tubeChart_source`, `tubeChart_mem_levelTube`, `tubeChart_locθ₀`,
  `fst_eq_locθ₀_of_tubeChart`, `shrinksInside_rel_wStage`, `shrinksInside_wStage₀`, `wStage_succ_subset`,
  `relPlane_inter_wStage` depend only on `propext`, `Classical.choice`, `Quot.sound`.
- Theorems: `glueCharts` (charts agreeing with one global map and sharing one global left inverse glue), `junction`
  (two charts glued along a wall, Mathlib `piecewise`); `tubeChart : OpenPartialHomeomorph (Real.Angle × ℂ) _` with
  explicit inverse `tubeG` (six pieces: four graph arcs, two flattened polar hooks; four wall junctions);
  `mem_tubeChart_source` (source ⊇ `Real.Angle × ball 0 3`); **`tubeChart_mem_levelTube`** (image of the closed
  2-tube inside the original `levelTube (1/64)`, with an explicit nearest original-loop point for every piece);
  `tubeChart_locθ₀` / `fst_eq_locθ₀_of_tubeChart` (plane slice). 4D: `levelProd`, `ι₀ = levelProd tubeChart levelAff`,
  `ιW = ι₀ ≫ shiftMap`, `ι₀ '' solidTorus 2 ⊆ localTube`, `ιW '' solidTorus 2 ⊆ relLocalTube`, the plane conditions,
  the contraction of `Dz`; `stageChart (k+1) = ιW ≫ stageChart k`, `wStage k = stageChart k '' solidTorus 2`;
  **`shrinksInside_rel_wStage : ShrinksInside wStage relPlane`** (all hypotheses of
  `shrinksInside_rel_of_localLevelStages` discharged) and **`shrinksInside_wStage₀ : ShrinksInside wStage₀ ∅`** (all
  hypotheses of `shrinksInside_of_localLevelStages` discharged).
- Geometry note: the tube's core is a smoothing of `levelLoop` (hooks are flattened half-ellipses, the connectors are
  slanted). It does not replace `levelLoop`: what the consumers use is the containment in `levelTube (1/64)`, which
  is proved, and all estimates of LocalLevelUnclasp/LocalLevelRelUnclasp are stated for `levelTube (1/64)`.
- Unresolved: this is the unramified single-level (one Whitehead continuum) case. Open: the Cantor-level ramified
  datum (`2^k` charts per stage), threading disks in standard position, Step 3 (Addenda C/E), the CH-side datum, and
  the defining-sequence data for the quotient map. Not a theorem about Freedman's actual design or `CH_Q`.

## 2026-10-19 UTC — WhiteheadChartStages.lean (one charted standard Whitehead decomposition: Step 1 and Lemma 8.1)

- Source: `research/git_claude/shrinking/WhiteheadChartStages.lean` (177 lines, sha256 prefix `e3c1888c8710facd`). Dependencies:
  WhiteheadStages (`d0fbb996`), DefiningSequenceCompact, DefiningSequence (merged library).
- Command: author compile (`leancheck.sh`): exit 0, zero errors, zero warnings. `#print axioms`:
  `shrinksInside_rel_chartStage`, `shrinksInside_chartStage₀`, `nearHomeomorphismRel_of_chartStage`,
  `nearHomeomorphism_of_chartStage₀` depend only on `propext`, `Classical.choice`, `Quot.sound`.
- Theorems: for any metric `X` and chart `e : Ambient ⇀ X` with `solidTorus 2 ⊆ e.source`:
  `shrinksInside_rel_chartStage : ShrinksInside (chartStage e) (e '' (relPlane ∩ solidTorus 2))`; with
  `solidTorus 1 ⊆ e.source`: `shrinksInside_chartStage₀ : ShrinksInside (chartStage₀ e) ∅`. For compact metric
  `X`, `Y` and a continuous surjection `f` whose nondegenerate fibres are the components of `⋂ chartStage e k`
  (hypotheses of `definingSequenceData_of_nested`): `nearHomeomorphismRel_of_chartStage` (relative to the plane
  disk) and `nearHomeomorphism_of_chartStage₀`.
- Unresolved: the decomposition map `f` is a hypothesis (its fibre conditions are to be discharged by its
  constructor); the full design (Cantor levels, ramification, ± clasps) and the threading-disk family are next.

## 2026-10-19 UTC — DesignTree.lean (the design's ramified, signed, Cantor-level Whitehead stages)

- Source: `research/git_claude/shrinking/DesignTree.lean` (743 lines, sha256 prefix `da8195f32398c118`). Dependency:
  WhiteheadChartStages (`210e932d`).
- Command: author compile (`leancheck.sh`): exit 0, zero errors, zero warnings. `#print axioms`:
  `DesignTree.shrinksInside_rel_stage`, `DesignTree.shrinksInside_stage`, `shrinksInside_rel_uniformTree`,
  `connectedComponentIn_iUnion_subset` depend only on `propext`, `Classical.choice`, `Quot.sound`.
- Theorems: children `childD (lvlC b)` (tube chart times a level map onto the lower/upper free sub-interval, strand
  shift) with plane, slice and disjointness lemmas; placements `subTorus` (parallel sub-tori) and `reflW` (sign `-`);
  `DesignTree` (tori `N k`, ramification `r`, signs, injective parent map to (sub-torus, level half));
  model charts `χ`, sub-torus charts `ξ`; disjointness of all tori of one depth; plane incidence through the tree;
  contraction of the meridional slice; `connectedComponentIn_iUnion_subset`; **`shrinksInside_rel_stage`**:
  for every design tree and every root chart `e` with `solidTorus 2 ⊆ e.source`, the design stages shrink inside
  each other relative to the root plane disk (all hypotheses of `shrinksInside_rel_of_localLevelStages`
  discharged); `shrinksInside_stage` (no fixed set); nonvacuity `uniformTree r s` (words in `Fin r × Bool`).
- Freedman 1982 §5–§8: this is the model's "X_n = ⋃ X^e_n × I_e" with ramification and ± clasps; the CH-side
  identification of an actual design with a `DesignTree` and root chart is not part of this file.
- Unresolved: threading disks beyond the root plane (one disk per box), Step 2 nullity/flatness of the disk family,
  Step 3, the decomposition map, and the CH-side datum.

## 2026-10-19 UTC — WhiteheadDefining.lean (CL-003-WHDEFINING) and DesignDefining.lean

- `WhiteheadDefining.lean` (commit `cd036f85`; record and handoff in
  `research/git_claude/shrinking/whitehead-defining-build/`): `whiteheadContinuum` (nonempty, compact, connected),
  `definingSequenceData_wStage`, `shrinkableRel_wStage` for the exact collapse hypothesis. Standard three axioms.
- `DesignDefining.lean` (149 lines, sha256 prefix `f87e3fdb763eb1f6`), on `DesignTree` (`d07d4d52`): author compile exit 0,
  zero errors, zero warnings; `DesignTree.definingSequenceData_stage` and `DesignTree.shrinkableRel_stage` depend
  only on `propext`, `Classical.choice`, `Quot.sound`. For every design tree and root chart, and every continuous
  `π : X → Y` whose fibres are exactly the branches (`π x = π y ↔ x = y ∨ ∀ k, sameTorus k x y`): the defining
  sequence data (components of a stage are its tori; smallness via the closed relation "common torus of depth k"
  in the compact first stage) and `ShrinkableRel π (e '' (relPlane ∩ solidTorus 2))`. No compactness of `X`.
- Unresolved: a quotient `π` with these fibres (metrization), the near-homeomorphism conclusion (compactness or
  localization), threading disks beyond the root disk, Steps 2–3, Theorem 8.1, the CH-side datum.

## 2026-10-19 UTC — WhiteheadQuotient.lean (CL-003-WHQUOTIENT) and DesignQuotient.lean (CL-003-DESIGNQUOTIENT)

- `WhiteheadQuotient.lean` (commit `29d7dd61`, record `research/git_claude/shrinking/whitehead-quotient-build/`):
  actual metric collapse `whQuotMap : Ambient → WhQuot` with the exact fibre law; `definingSequenceData_whQuotMap`,
  `shrinkableRel_whQuotMap`, no hypotheses. Exit 0, zero warnings, standard three axioms.
- `DesignQuotient.lean` (216 lines, sha256 prefix `91ca3d07b2bedc48`, commit `a9d37700`, record
  `research/git_claude/shrinking/design-quotient-build/`): actual metric quotient of any design tree's branch
  decomposition; `exists_designQuotient_ambient` gives `π : Ambient → Y` with exactly
  `π x = π y ↔ x = y ∨ ∀ k, D.sameTorus e k x y`, `DefiningSequenceData π (D.stage e)` and
  `ShrinkableRel π (e '' (relPlane ∩ solidTorus 2))`. Author compile and independent audit exit 0, zero warnings,
  standard three axioms. Earlier compiled WIP `ec3a6c09` is superseded.
- Unresolved: near-homeomorphism on noncompact `Ambient` (localization), threading disks below the root disk,
  Steps 2–3, Theorem 8.1 for α, CH-side identification.

## 2026-10-19 UTC — DesignCompactCore.lean (CL-003-DESIGNCOMPACT)

- `DesignCompactCore.lean` (168 lines, sha256 prefix `92c62ad7daa73b0c`, commit `71ba8030`, record
  `research/git_claude/shrinking/design-compact-core-build/`): `DesignTree.nearHomeomorphismRel_core`,
  `DesignTree.exists_homeomorph_core`, `DesignTree.nonempty_homeomorph_core` on the compact core `D.stage e 0` of
  the actual design quotient; generic `shrinkableRel_restrictPiece`, `nearHomeomorphismRel_restrictPiece`. Author
  compile and independent audit exit 0, zero warnings, standard three axioms.
- Unresolved: `IsClosedMap` of the design quotient map (needs a lower bound in the finite collapse statement, root
  decision), `SupportedIn` and frontier agreement (no obstacle), Casson-handle identification, Theorem 8.1.

## 2026-10-19 UTC — DesignCoreBoundary.lean (author work after CL-003-DESIGNCOMPACT)

- `DesignCoreBoundary.lean` (216 lines, sha256 prefix `016bff70185bc52f`, commit `19af4a5c`, record
  `research/git_claude/shrinking/design-core-boundary-build/`): `lemma81_root_disk`, `nearHomeomorphismRel_core_frontier`,
  `supportedIn_core`, conditional `nearHomeomorphism_designQuotMap_of_isClosedMap` (explicit `IsClosedMap`
  hypothesis). Author compile and independent audit exit 0, zero warnings, standard three axioms.

## 2026-10-19 UTC — DesignProperQuotient.lean and DesignAmbientEquivalence.lean (CL-003-DESIGNAMBIENT)

- Commit `063f21a3`, record `research/git_claude/shrinking/design-ambient-build/`: `isClosedMap_of_modulus`,
  `isClosedMap_collapseMap`, `isClosedMap_whQuotMap`, `exists_homeomorph_glue_rel`, unconditional
  `Whitehead.nearHomeomorphism_whQuotMap` and `Whitehead.exists_homeomorph_whQuot`, conditional
  `DesignTree.exists_ambient_homeomorph_of_isClosedMap`. Author compiles and independent audit exit 0, zero warnings,
  standard three axioms.
- Proposed, not applied: lower-bound patch to `DesignQuotient.lean`, validated in scratch end to end.

## 2026-10-19 UTC — lower-bound patch applied under the user's authorization (CL-003-DESIGNAMBIENT, `6a29c34a`)

- `DesignQuotient.lean` (262 lines, sha256 prefix `0a94b3558d2590b1`): `designQuotMap_lowerBound`;
  `DesignProperQuotient.lean` (134 lines, `f03ed33abc441b11`): `DesignTree.isClosedMap_designQuotMap`;
  `DesignAmbientEquivalence.lean` (209 lines, `6ac65c8d335cad3f`): unconditional `DesignTree.exists_ambient_homeomorph`,
  `DesignTree.nearHomeomorphism_designQuotMap`, `nearHomeomorphism_designQuotMap_uniformTree_model`.
- Five-file chain exit 0, zero warnings; independent audit exit 0, 12 terminals on `propext`, `Classical.choice`,
  `Quot.sound`. Record: `research/git_claude/shrinking/design-ambient-build/`.

## 2026-10-19 UTC — DesignSubtree.lean (CL-003-DESIGNSUBTREE)

- `DesignSubtree.lean` (180 lines, sha256 prefix `a0b831d8bc51a640`, commit `b19cbca5`, record
  `research/git_claude/shrinking/design-subtree-build/`): `DesignTree.anc`, `DesignTree.sub`, `sub_χ_apply`,
  `sub_torus`, `sub_stage` (exact packet statement), `sub_root_source`, `shrinksInside_rel_sub`, root/zero/empty
  cases. Author compile and independent audit exit 0, zero warnings, standard three axioms.

## 2026-10-19 UTC — DesignDiskLemma81.lean (per-disk Lemma 8.1, successor named by CL-003-DESIGNSUBTREE)

- `DesignDiskLemma81.lean` (179 lines, sha256 prefix `2e2eedd9aad34d06`, commit `1473870d`, record
  `research/git_claude/shrinking/design-disk-lemma81-build/`): `shrinksInside_rel_disk`, `diskBoundary_disjoint_stage`,
  `lemma81_disk`, `exists_ambient_homeomorph_disk`, `DefiningSequenceData.shiftAdd`. Author compile and independent
  audit exit 0, zero warnings, standard three axioms.

## 2026-10-19 UTC — DesignThreadDisks.lean (CL-003-THREADDISKS)

- `DesignThreadDisks.lean` (180 lines, sha256 prefix `f5a7326ec2ef41a9`, commit `78fda8a4`, record
  `research/git_claude/shrinking/design-thread-disks-build/`): `ThreadDiskIndex`, `threadDisk`,
  `threadDisk_pairwise_disjoint`, `threadDisk_fiber_unique`, `threadDisk_image_pairwise_disjoint`,
  `disjoint_relPlane_highTorus`. Author compile and independent audit exit 0, zero warnings, standard three axioms.

## 2026-10-19 UTC — DesignThreadDisks.lean nullity (CL-003-THREADDISKS, next item)

- Commit `f4ed17e7`; 289 lines, sha256 prefix `e74d22e952c3d9f0`: `threadDisk_diam_le`, `threadDisk_null`,
  `threadDisk_image_null`. Author compile and independent audit exit 0, zero warnings, standard three axioms.

## 2026-10-19 UTC — ChartPlaneFlat.lean and DesignThreadFlat.lean (CL-003-THREADFLATNESS)

- Commit `2667e693`, record `research/git_claude/shrinking/design-thread-flatness-build/`: `isFlatTwoCell_chartPlane`
  (380 lines, sha256 prefix `29ad187de1d4d6c4`), `threadDisk_flat`, `nearHomeomorphismRel_threadDisk`,
  `threadDisk_image_flat` (58 lines, `ca4446e6b63e7a5a`). Author compiles and independent audit exit 0, zero warnings,
  standard three axioms.

## 2026-10-19 UTC — DesignCompactStep2.lean and DesignCompactThreadFlat.lean (CL-003-COMPACTTHREADFLAT)

- Delivery A `b1ab48ec`: `DesignCompactStep2.lean` (169 lines, sha256 prefix `737f9a9b740f129b`),
  `exists_compact_thread_neighborhood`; approved strengthening `exists_flatChart_subset` in `ChartPlaneFlat.lean`
  (394 lines, `cc2db4a11be2b104`).
- Delivery B `0d5448f4`: `DesignCompactThreadFlat.lean` (101 lines, `ca125e16b8efcd45`),
  `nearHomeomorphismRel_threadDisk_on_compact`, `exists_compact_thread_flat_images`.
- All compiles and audits exit 0, zero warnings, standard three axioms. Record:
  `research/git_claude/shrinking/design-compact-step2-build/`.

## 2026-10-19 UTC — NullDecomposition.lean and DesignSecondQuotient.lean (Step 2 second quotient, author work)

- `NullDecomposition.lean` (212 lines, sha256 prefix `87afe35e2b72719c`; `37c5fc6a`, `e887b7fa`): `isClosed_nullRel`,
  `isClosedMap_mk_nullSetoid`, `t2Space_quotient_nullSetoid`, `secondCountable_quotient_nullSetoid`,
  `exists_nullQuotient`.
- `DesignSecondQuotient.lean` (138 lines, `3d50ed5ff88a2b0e`; `180777e3`): `exists_step2_model`.
- Compiles and audit exit 0, zero warnings, standard three axioms. Record:
  `research/git_claude/shrinking/design-second-quotient-build/`.
