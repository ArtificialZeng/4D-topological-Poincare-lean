# Inventory of the existing shrinking tools (2026-11-10)

<!-- Report of a read-only survey agent commissioned by the lead before leaves I5/I6 (Freedman §7–§8 on the ideal
     path design). NOT verified line by line by the lead; statements are abbreviated by the agent. Paths are relative
     to `claude/research/git_claude/shrinking/` unless stated. Nothing here is a proof.
     The original theorem is INCOMPLETE. -->

I've finished the inventory. Nothing was edited, and the only git command was a read-only `git log`.

**The main gaps up front:**
- **Freedman 7.1 (BSC):** only the compact, constant-ε form exists. The proper/majorant form is explicitly put off.
- **Freedman 7.4 proper:** the Shapiro–Bing–Andrews–Rubin (Wh)×ℝ level theorem exists only as a conditional criterion. It is never applied to an actual decomposition.
- **Addenda C and E:** nothing found.
- **October prototype:** it never reaches a shrinking or ABH ("approximable by homeomorphisms") statement. Its strongest results are the disk family plus the fibre law and injectivity of its collapse map.

**Two design objects; don't mix them up.**
- **The "prototype"** is unramified. It is one rotated chain `rotStage`, with `protoX k`, `whSpatial`, the placed disks `placedDisk` and the collapse map `levelCollapse`. It runs from `WhiteheadSpanningDisk*` and `WhiteheadRotated/TaggedRelevel` through `WhiteheadGapFamily`, `WhiteheadOuterInduction`, `WhiteheadWhSlices`, `WhiteheadWhComponents`, `WhiteheadLimitQuotient`, `WhiteheadPlacedFlat` and `WhiteheadDiskNullity`, ending at `WhiteheadProtoX` (dated 2026-10-19).
- **The "model design"** is `DesignTree` (ramified and signed; tori are charted copies of S¹×D³ in `Ambient = S¹×ℝ×ℂ`). It has the actual quotient `designQuotMap` and the Step 1–2 results.

All paths below are relative to `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking/`.

## A. Bing shrinking criterion and ABH
- **`NearHomeomorphism`** (ABH) is defined in `Poincare4D.FiniteShrinking`, which is outside the searched directories. I saw only its uses, not its definition.
- **`Shrinkable f`** (`BingShrinking.lean:43`): for every ε there is `k : X ≃ₜ X` making every fibre ε-small and moving `f` by less than ε.
- **`nearHomeomorphism_iff_shrinkable`** (`BingShrinking.lean:271`): for compact metric X, Y and a continuous surjection, ABH ⇔ shrinkable. One direction is `:50`; the Baire direction is `:178`.
- **Pairs (7.1 Addendum)**, `RelativeBing.lean`:
  - Definitions: `ShrinkableRel f A` (`:30`, the k fix A) and `NearHomeomorphismRel f A` (`:35`, the homeomorphisms agree with f on A).
  - Main theorems: `nearHomeomorphismRel_of_shrinkableRel` (`:106`) and the iff `:201`, compact.
  - Fact 7.2: `nearHomeomorphism_of_comp_eq` (`:210`).
  - Relative versions of Facts 7.1/7.2: `RelativeFacts.lean:26` (`NearHomeomorphismRel.comp`) and `:46`.
- **Defining-sequence form**, `DefiningSequence.lean`:
  - `DefiningSequenceData` (`:30`) and `ShrinksInside T A` (`:41`).
  - `shrinkableRel_of_definingSequence` (`:48`) and `nearHomeomorphismRel_of_definingSequence` (`:81`, compact X, Y).
  - `definingSequenceData_of_nested` (`DefiningSequenceCompact.lean:122`) supplies the data from nested closed stages.
- **Noncompact extension**, `Localization.lean`:
  - `SupportedIn` (`:31`) and `glue_homeomorph` (`:44`).
  - `nearHomeomorphism_of_nearHomeomorphismRel_subtype` (`:146`): needs a closed map, a compact saturated K, and ABH on K relative to `frontier K`.
- **Proper/majorant form:** NOT FOUND. `BingShrinking.lean:26` says it is "a later batch".

## B. Null, star-like and cellular decompositions
- **Countable-null** is the hypothesis `∀ δ>0, (LargeFiberValues π δ).Finite`. `LargeFiberValues` is defined outside scope; I saw only its uses.
- **`NullFamily`** (`Theorem81Assembly.lean:46`), with the Step 2 glue `largeFiberValues_finite_of_nullFamily` (`:53`).
- **Null quotient** (`NullDecomposition.lean`): `isClosed_nullRel` (`:34`), `nullSetoid` (`:73`), and `exists_nullQuotient` (`:192`), which builds an actual metric quotient with exactly the null-relation fibres.
- **Star-likeness:** `starLike`/`closedStar` (`StarLike.lean:31–37`) and `exists_continuous_radius` (`:151`). The `StarLikeChart T` structure (`StarLikeChart.lean:88`) is a partial homeomorphism to `Cone Z` (Z compact metric) sending T onto `{t ≤ q z}` with q upper semicontinuous.
- **Lemma 7.1:** `FibreLocallyShrinkable` (`NullShrinking.lean:40`) and `fibreLocallyShrinkable_of_starLikeChart` (`StarLikeShrinking.lean:134`).
- **Countable-null + locally shrinkable ⇒ shrinkable:**
  - Absolute: `NullShrinking.lean:246` and `:287`.
  - Relative: `NullShrinkingRel.lean:172` and `:213`. Its header says this does **not** cover Lemma 8.1 (Cantor-many elements).
- **Theorem 7.2 (compact, constant ε):**
  - `shrinkable_of_countableNull_of_starLike` (`StarLikeShrinking.lean:477`) and `nearHomeomorphism_of_countableNull_of_starLike` (`:489`).
  - Relative, for fibres disjoint from a closed A: `NullStarLikeRel.lean:75` and `:89`.
- **"Theorem 9.1 shrinking tools":** I found no declaration or docstring with that name in these directories. The only §9 mention is `BingShrinking.lean:15`. They probably live in `Poincare4D.FiniteShrinking`, outside the searched directories (unverified). The relative/countable tools that are here are the two bullets above.

## C. Whitehead-specific shrinking
- **Model moves on `S¹×ℝ×ℂ`:**
  - `WhiteheadModel` (`circleShear`, `fibreTwist`) and `BoxShrink` (the box shrink in a chart).
  - `MoveTools`: `fibreShear` (`:32`, the "lift") and `exists_boxShrinkIter_le_half` (`:210`).
  - `LevelMoves`: `levelLift`, `dehnShear` (the twist), `levelBoxShrinkIter`.
- **`BoxChartShrinking`:** the `BoxChart` structure (`:164`) and `shrinksInside_of_boxCharts_of_move` (`:256`). If a move g, supported in `T i` and fixing A, puts each component of `T(i+1)` into the half-box of one of finitely many disjoint charts, then `ShrinksInside T A`. Partial-chart version: `StandardStages.lean:166`.
- **Addendum B on the model:**
  - `Unclasp.exists_unclasp_tube` (`:618`): there are k and r₀>0 with `whiteheadTube r₀ ⊆ solidTorus 1` and `boxNorm (unclaspMove k p) ≤ 1/2`.
  - Disk-fixing version: `RelUnclasp.exists_unclasp_rel` (`:482`).
- **Charted stages (Addendum D style):**
  - `shrinksInside_of_standardWhiteheadStages` (`StandardStages.lean:264`): components lie in charted `standardTube`s, giving `ShrinksInside T ∅`.
  - Relative version: `RelStandardStages.lean:37` (needs equicontinuous charts).
  - Local level versions: `LocalLevelUnclasp.lean:421` and `LocalLevelRelUnclasp.lean:725`.
- **Theorem 7.4 criterion (Wh×ℝ, level sets):**
  - `nearHomeomorphism_of_levelWhiteheadStages` (`LevelStages.lean:120`): hypotheses are `LevelMoveData`, charts φ, fibres in charted level sets of `tube (r k)` with `r k → 0`, `hvert` and `hslab`; conclusion `NearHomeomorphism f`.
  - Concrete move: `exists_levelMove` (`LevelUnclasp.lean:498`), which is lift + twist.
  - Standard-tube instance: `nearHomeomorphism_of_standardLevelStages` (`LevelUnclasp.lean:539`).
  - grep finds no caller of either theorem anywhere in the directory.
- **Actual single continuum:**
  - `wStage` and `shrinksInside_rel_wStage` (`WhiteheadStages.lean:301`); unshifted `shrinksInside_wStage₀` (`:352`).
  - `definingSequenceData_wStage` and `shrinkableRel_wStage` (`WhiteheadDefining.lean:121`, `:168`).
  - `WhiteheadQuotient`: `collapseMap_eq_iff` (`:92`) and `shrinkableRel_whQuotMap` (`:136`).
  - `nearHomeomorphism_whQuotMap` (`DesignAmbientEquivalence.lean:144`, unconditional).
  - For any chart: `nearHomeomorphismRel_of_chartStage` (`WhiteheadChartStages.lean:157`) and `nearHomeomorphism_of_chartStage₀` (`:168`).
- **The named prototype modules** (none of them proves any shrinking or ABH):
  - **`WhiteheadLimitQuotient`:** `whSpatial` is compact, nonempty and connected (`:40–48`). `levelCollapse_eq_iff` (`:78`): the fibres are points or `whSpatial×{t}`. `quotient_injectivity_checkpoint` (`:100`): the collapse is injective on the union of the placed disks. Not claimed: identification with the design's `i∘π` or `α`, flatness, nullity, Casson standardness, DET, Poincaré.
  - **`WhiteheadDiskNullity`:** `placedDisk_radial_diam_lt` (`:35`), `dist_levelCollapse_le` (`:53`), `placedDisk_levelCollapse_null` (`:66`), `exists_outer_family_null` (`:86`). It imports DS068's `uniform_infDist_eventually` without re-proving it.
  - **`WhiteheadWhSlices`:** `whSpatial` (`:35`), `whSlice` (`:38`), `placed_mem_whSpatial_iff` (`:74`), `exists_outer_family_wh` (`:85`). Not claimed: that the slices are exactly the components (supplied later by `WhiteheadWhComponents`), ramified/signed designs.
  - **`WhiteheadWhComponents`:** `isPreconnected_iInter_of_antitone` (`:33`), `isConnected_rotStage` (`:89`), `connectedComponentIn_whSet` (`:185`, components are the slices), `exists_outer_family_components` (`:204`).
  - **`WhiteheadOuterInduction`:** `outerSeq` (`:163`), `exists_outer_family` (`:222`) giving properties (1)–(4). Not claimed: tags of one gap physically disjoint, ramification, Casson pair.
  - **`WhiteheadProtoX`:** `protoX` (`:33`), `interior_protoX_inter_openGap` (`:71`), `middleThirdBoxes_eq` (`:83`), `futureUpperBoxes_eq` (`:110`), `iInter_protoX` (`:121`, ⋂ X_k = whSet).
  - **`WhiteheadUpperDiagonal`:** `upperBox` (`:53`), `placedDisk` (`:65`), `rotStage_add` (`:142`), `isCompact_upperBox` (`:201`), plus `exists_finite_layer_clearance` (uses DS063). Not claimed: membership in A, outer induction, physical tag disjointness.
  - **`WhiteheadGapFamily`:** `SubinductionDisk` (`:44`), `sameDepth_gap_separated` (`:100`), `exists_gap_family` (`:164`). Not claimed: segregation across depths, X_n.
- **Names in your list with no match:** `Shear`, `spanBox`, `slide` and `relevel` exist only in the forms above (`fibreShear`, `circleShear`, `dehnShear`, `spanMap`; `WhiteheadRotatedRelevel` and `WhiteheadTaggedRelevel` are prototype height re-leveling, not shrinking). There is no `slide` declaration.

## D. Flat cells
- **`IsFlatCellOf W C`** (`FlatCellStar.lean:30`): C is the image of `W ∩ closedBall 0 1` under an open embedding of all of E.
- **Definitions:** `IsFlatTwoCell` (`:117`, W is the standard plane in ℝ⁴) and `IsFlatFourCell` (`NullStarLikeRel.lean:60`).
- **Star-like:** `IsFlatCellOf.nonempty_starLikeChart` (`:46`), `IsFlatTwoCell.nonempty_starLikeChart` (`:121`), and `IsFlatFourCell.nonempty_starLikeChart` (`NullStarLikeRel.lean:63`).
- **Null families of flat cells shrink:**
  - `shrinkable_` / `nearHomeomorphism_of_countableNull_of_flatTwoCells` (`FlatCellShrinking.lean:29`, `:37`).
  - Relative: `NullStarLikeRel.lean:99`, `:108`.
  - A single flat 4-cell: `nearHomeomorphismRel_of_single_flatFourCell` (`:120`).
- **Persistence through a quotient:** `IsFlatCellOf.image_homeomorph` (`FlatPersistence.lean:34`); `NearHomeomorphismRel.image_flat` / `image_flatTwoCell` / `image_flatFourCell` (`:48`, `:55`, `:59`).
- **Producers of flat cells:** `isFlatTwoCell_chartPlane` (`ChartPlaneFlat.lean:383`), `isFlatTwoCell_heightLift_truncDisk` (`WhiteheadSpanningDiskFlat.lean:544`), `IsFlatTwoCell.image_of_openOn` and `isFlatTwoCell_placedDisk` (`WhiteheadPlacedFlat.lean:309`), `DesignTree.threadDisk_flat` and `threadDisk_image_flat` (`DesignThreadFlat.lean:33`, `:50`).

## E. Strongest prototype result and its "not claimed" list
- **Strongest results:**
  - `exists_outer_family_null` (`WhiteheadDiskNullity.lean:86`): one family of placed disks over all gaps and tags with tagged output; each is an `IsFlatTwoCell`; it lies in A−J; distinct gaps are disjoint; (3)/(4) hold for the components of `whSet`; and the `levelCollapse` images are null.
  - Alongside it: `levelCollapse_eq_iff` and `quotient_injectivity_checkpoint` (`WhiteheadLimitQuotient`), and `iInter_protoX`.
- **What is not proved:** no `Shrinkable`, `ShrinksInside` or `NearHomeomorphism` statement about `levelCollapse`, `protoX` or `rotStage` (grep is empty). `levelCollapse` is exactly the (Wh)×ℝ level decomposition. That is the 7.4 situation, so the prototype has the decomposition but not the shrink.
- **Not claimed, collected from the headers:** identification with the signed/ramified design's `i∘π` or `α`; flatness and nullity *of images*; gaps⁺/holes⁺; branch-dependent X^e_n of an arbitrary design; the Casson pair; standardness; DET; Poincaré; physical disjointness of tags in one gap; infinite-tower conjugacy and smoothness (`WhiteheadRotationPair`).
- **A possible connection, untested:** `tubeChart_mem_levelTube` (`WhiteheadTube.lean:1890`) puts the prototype's chart image inside `levelTube (1/64)`, the tube used by `nearHomeomorphism_of_standardLevelStages`.

## Scope reports
- **`git_claude/actual_design_decomposition/REPORT.md`:** a Theorem 5.3-type quotient homeomorphism K_Q on the root boundary. It says explicitly that it uses no shrinking.
- **`git_claude/residual_quotient`:** has only an ACK.md (reuses the library's `NestedDecomposition`).
- **`git_claude/shrinking`:** has no REPORT or HANDOFF at the top level.
- **The three `*_nullity` scopes** concern null-homotopy of cut loops and are unrelated.
- **`git_codex/claude_new_shrinking_intake/REPORT.md`:** a read-only review of MoveTools, Unclasp, StandardStages and FlatPersistence (semantic PASS, kernel acceptance kept separate). Its named next obligation is actual parent/child solid-torus placement and chart-containment data, or a theorem "inessential thickening ⇒ supported small move".
- **`git_codex/native_uniform_pair_tube_shrink`:** Morse gradient-strip tubes, unrelated; it has no report.

## Summary table
| Freedman | Status |
|---|---|
| 7.1 | EXISTS, compact metric, constant ε: `nearHomeomorphism_iff_shrinkable`, `BingShrinking.lean:271`. The noncompact case goes through `Localization.lean:146`. Majorant form NOT FOUND. |
| 7.1 Addendum | EXISTS, compact, "agree on A" form: `nearHomeomorphismRel_iff_shrinkableRel`, `RelativeBing.lean:201`. |
| 7.2 | EXISTS, compact, constant ε: `shrinkable_of_countableNull_of_starLike`, `StarLikeShrinking.lean:477`. Relative: `NullStarLikeRel.lean:89`. |
| 7.4 | PARTIAL: criterion `nearHomeomorphism_of_levelWhiteheadStages` (`LevelStages.lean:120`) and `…standardLevelStages` (`LevelUnclasp.lean:539`), with the model move proved. Never applied; no (D²×S¹/Wh)×ℝ ≅ D²×S¹×ℝ. |
| 7.4-A | PARTIAL: tree form only as a 4D defining sequence for the model `DesignTree` (`DesignTree.lean:702`; `nearHomeomorphism_designQuotMap`, `DesignAmbientEquivalence.lean:187`). Not the level form. |
| 7.4-B | PARTIAL: charted standard tubes only (`exists_unclasp_tube`, `Unclasp.lean:618`; `BoxChartShrinking.lean:256`; `nearHomeomorphism_whQuotMap`, `:144`). General "null-isotopic ⇒ shrinks" NOT FOUND. |
| 7.4-C | NOT FOUND |
| 7.4-D | EXISTS for charted standard or model stages: `StandardStages.lean:264`, `LocalLevelUnclasp.lean:421`, `WhiteheadChartStages.lean:168`. Not for actual §6 data. |
| 7.4-E | NOT FOUND |
| Lemma 8.1 | EXISTS for model/charted stages: `RelStandardStages.lean:37`, `LocalLevelRelUnclasp.lean:725`, `WhiteheadChartStages.lean:157`, `lemma81_disk` (`DesignDiskLemma81.lean:141`), `lemma81_root_disk` (`DesignCoreBoundary.lean:166`). Persistence: `FlatPersistence.lean:48`. |
| §8 Step 1 | EXISTS for the model `DesignTree`: `exists_ambient_homeomorph` (`DesignAmbientEquivalence.lean:180`, relative to the root disk). Not for an actual Casson design. |
| §8 Step 2 | EXISTS abstractly (`NullStarLikeRel.lean:108`). For the model: `exists_two_stage_shrink` (`DesignTwoStageShrinking.lean:37`), `nearHomeomorphism_step12_model` (`DesignStep12Shrink.lean:42`), both with an empty relative set; the `hdisj₂` hypothesis is still open. |
| §8 Step 3 | PARTIAL: only the abstract consumer `theorem81_assembly` (`Theorem81Assembly.lean:102`), with `hnull₃` and `hstar₃` as hypotheses. No Q_i or type II elements are built anywhere (`DesignStep12Shrink.lean:19`). |
