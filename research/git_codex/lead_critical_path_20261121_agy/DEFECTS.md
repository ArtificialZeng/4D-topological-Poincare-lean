# Frozen-Statement and Interface Defects Found Since 2026-11-16 (`DEFECTS.md`)

Every defect below has verified Lean evidence in `/Users/zeng/Lean4D-worktrees/integration` (or the cited unintegrated author worktree) and is **flagged for the lead's decision**. Items 1–7 are defects in **frozen critical-path statements/interfaces**; Item 8 documents **refuted 2026-11-18 replacement designs** (so Wave 2 does not resume them); Item 9 documents a live **contract-version mismatch** across frozen Row 8 / Row 10 files.

---

## DEFECT #1 — **[LEAD DECISION REQUIRED]** B7a frozen `subTowerTarget` (`SubTower.smooth` at the real rim) — FORMALLY REFUTED

- **Offending frozen statement:** `Poincare4D.Row4Design.subTowerTarget` & `SubTower.smooth` (`research/git_claude/lead_row4_design/source/R4DStatements.lean:209-226`), requiring `SmoothEmbedding4 into` with exact closed image `range into = branchSet Q m a` into the host's canonical rounded-collar `SmoothStage`.
- **Evidence theorems:**
  - `Poincare4D.B7A.not_subTowerTarget : ¬ Poincare4D.Row4Design.subTowerTarget` (`research/git_codex/lead_b7a_pinned_counterexample/source/B7APinnedUnary.lean:36`, commit `bcfe0b298d`, unconditional!).
  - `Poincare4D.B7A.not_smoothEmbedding4_of_exact_branch_range` (`lead_b7a_canonical_range/source/B7ACanonicalRange.lean`, `370c4aaadf`) and `Poincare4D.B7A.not_injective_of_halfSpace_bounds` (`lead_b7a_rim_rank/source/B7ARimRankAnalytic.lean`, `9c0303172a`): at the real rim `C.Γ (0, s.delta)` in `SSRimCharts.rimChart C 0 0`, the branch image satisfies two independent half-space inequalities (`0 ≤ y 0` and `y 2 ≤ 0`), forcing `mfderiv` to be non-injective for *any* continuous map with exact branch image.
- **Dependents:** `R08.4.SUB`, `R08.4.GRAFT`, `R08.4.GRAFTPI1`, `R08.4.SEVEN`, `R4DAssembly.theorem42Strong_of` (L275), `theorem44Strong_of` (L361), `row4_of_leaves` (L380).
- **Recommended repair (smallest consumer-preserving change):** Delete the ambient `smooth` field from `Row4Design.SubTower` — i.e., adopt the already-compiled `Row4Design.TopologicalSubTower` (`lead_b7_topological_subtower/source/B7TopologicalSubTower.lean:21`), keeping `tower.smoothStage` (the child's own smooth structure), `embedding`, `range_eq`, `spine_eq`, `root_eq`, and optionally block-interior smoothness (`into_block_interior_smooth`). Check of `R4DAssembly.lean:275,361`: `theorem42Strong_of` and `theorem44Strong_of` **never invoke `SubTower.smooth`**; they only pass `P a` into `Graft` and read `(P a).tower` and `(P a).pin`, so every proof in `R4DAssembly.lean` stays valid verbatim once `Graft` (DEFECT #2) is repaired alongside it.

---

## DEFECT #2 — **[LEAD DECISION REQUIRED]** B7b frozen `Row4Design.Graft` at any depth-zero seam — PROVED UNSATISFIABLE (EMPTY)

- **Offending frozen statement:** `Poincare4D.Row4Design.Graft.upper_eq` (`R4DStatements.lean:229-233`), requiring `whole.into.into '' upperPart whole.tree (m+1) = ⋃ a, (P a).into '' range (J a).into.into`, combined with `whole.into.boundary_meet : range whole.into.into ∩ physicalBoundary Q (m+1) = range (rootMark Q (m+1))`.
- **Evidence theorems:**
  - `Poincare4D.Row4Design.not_nonempty_graft_of_root_seam` (`research/git_codex/lead_b7b_exact_graft_boundary/source/B7BExactGraftBoundary.lean:104`, commit `f811bcf258`), from `branch_root_boundary_subset` (L24) and `seam_rim_witness` (L54): for any depth-0 seam collar `C`, `C.Γ (0, s.delta)` lies in `(P a).into '' range (rootMark (P a).tree m) ∩ physicalBoundary Q (m+1)`, which `upper_eq` + `boundary_meet` forces into `range (rootMark Q (m+1))`, contradicting `C.off_seams`.
- **Dependents:** `R08.4.GRAFT`, `R08.4.GRAFTPI1`, `R08.4.SEVEN`, `R4DAssembly.theorem42Strong_of` (L275), `theorem44Strong_of` (L361), `row4_of_leaves` (L380).
- **Recommended repair (smallest consumer-preserving change):** Replace the rigid pointwise equality `Graft.upper_eq` by compressed-collar upper containment: require a family of collar-compressed child embeddings `compressed : ∀ a, C(Stage (J a).tree m, Stage Q (m+1))` (isotopic to `(P a).into ∘ (J a).into.into` relative to the child lower spines and mapping the child's `rootMark` strictly into `interior (Stage Q (m+1))` along the thinned root attaching torus, as already realized by `B7Theorem42Actual.actualPlacement`!) and set `upper_eq : whole.into.into '' upperPart whole.tree (m+1) = ⋃ a, range (compressed a)`. Check of `R4DAssembly.lean:275,361`: `theorem42Strong_of` and `theorem44Strong_of` only extract `W.whole` and pass `W` to `graftPi1Target` / `addendumSevenTarget`, so the assembly proofs remain valid unchanged.

---

## DEFECT #3 — **[LEAD DECISION REQUIRED]** H1 frontier `stagesMeetFrontier` not derivable from `OriginalRealization` fields

- **Offending frozen interface:** `OriginalCountableMorseDecomposition.OriginalRealization U` vs `Poincare4D.H1.Handle.stagesMeetFrontier R` (`research/git_claude/lead_h1_handle_leaf/source/H1HandleTargetR21.lean:183`), required by `improveTarget_three_of_WR21` (`H1HandleReduceR21.lean:113`) for every `R : OriginalRealization U`.
- **Evidence theorems:**
  - `sideNonContainment_requires_topBelowFour` (Round 15, `lead_h1_stages_frontier` / `AcceptH1FrontierAnchors`): proves `stagesMeetFrontier R` cannot be derived from the present fields of an arbitrary `R : OriginalRealization U` (the exhaustion `R.original_exhaustion 0` may miss the sides).
  - Resolution already compiled on 2026-11-18: `Poincare4D.H1.Handle.H1F.exists_anchoredOriginalRealization (R : OriginalRealization U) : ∃ R' : OriginalRealization U, InitialExhaustionMeetsSides R' ∧ stagesMeetFrontier R'` (`lead_h1_frontier_anchored_realization/source/H1FAnchoredRealization.lean`, commit `2a2c0683ea`), restarting the compact exhaustion on the **same** `U` and `W U`.
- **Dependents:** `R15.H1.FRONTIER` → `improveTarget R 3` → `H1Target R` → `H2TargetR21 R` → `OwnRealizationBlockCharts` → `terminal_of_ownProduct`.
- **Recommended repair (smallest consumer-preserving change):** **Do NOT edit `OriginalRealization` (avoids invalidating downstream Morse/H1 imports).** Instead, in `OwnRealizationBlockCharts` / `H1Target` consumer invocation (one step inside `terminal_of_ownBlockCharts`), replace the arbitrary `R` returned by `exists_original_countable_morse_decomposition` with `R' := anchoredOriginalRealization R` (on the *exact same* `U`), or add `stagesMeetFrontier R` as a hypothesis to `H1`–`H7` discharged once at the top via `exists_anchoredOriginalRealization`. Every proof of `H1`–`H7` remains valid verbatim.

---

## DEFECT #4 — **[LEAD DECISION REQUIRED]** H1 I3b literal closed-disk descent `diskDescend Δ` not embeddable with fixed boundary

- **Offending intermediate route:** Direct smoothing/embedding of `Poincare4D.H1.Handle.I3DiskSource.diskDescend Δ` (`lead_h1_i3_disk_source/source/H1I3DiskSource.lean:227`, commit `4d35770753`) holding the literal original path `γ` and its deformed image `δ` fixed.
- **Evidence:** Documented geometric obstruction (`integration/coord/resumptions/20261118-return/CURRENT.md:360`): the relative side deformation `R.bottom_deformation` / `R.top_deformation` fixes pointwise every point already lying in `sideSet U (s i)`. Thus if an arbitrary neat-frontier path `γ` touches `sideSet` at interior points, `lowerSemicircle` and `upperSemicircle` collide off `{±1}`, making any fixed-boundary embedding of `ClosedDisk` impossible. *(Note: frozen `Poincare4D.H1.Handle.i3GeometryW` in `H1HandleTargetR2.lean:226` is **NOT** refuted — only the literal fixed-boundary disk sub-route is!)*
- **Dependents:** `R15.H1.I3` (`i3GeometryW`), specifically Lanes 5–6.
- **Recommended repair (smallest consumer-preserving change):** Formally retire the literal fixed-boundary `diskDescend Δ` embedding route and ratify Codex's already-compiled replacement route (Lane 6: first replace `γ` in its exact relative path class by a strict-interior lower arc off `sideSet`, then construct the embedded smooth attaching circle + annular collar via `original_marked_normal_field`). Zero change to frozen `i3GeometryW` is required.

---

## DEFECT #5 — **[LEAD DECISION REQUIRED]** H2 `B2S7` frozen statement (`Poincare4D.B2S.B2S7`) — FORMALLY REFUTED by expanded collar

- **Offending frozen statement:** `Poincare4D.B2S.B2S7` (`research/git_codex/lead_h2_b2_spike/source/B2SStatements.lean:57-59`), quantifying over arbitrary `D : BoundaryData Z`, `S : MorseState D`, `C : NativePair S`, `X : OneCrossing C` without requiring `C.p, C.q ∉ closure D.N` (or `Disjoint (Crit S) (closure D.N)`).
- **Evidence theorems:**
  - `Poincare4D.B2S.no_pairRemoval_of_closure` & `not_b2s7_of_protected_crossing` (`lead_h2_b2s7_protected_collar_obstruction/source/B2SFixedCollar.lean:97,113`, commit `167b2b150c`): `Changes S T` forces `T.f = S.f` on open `D.N`; continuity of `tangentMap` + openness of the tangent-bundle projection force `mfderiv T.f = mfderiv S.f` on **`closure D.N`**, so no critical point in `closure D.N` can ever be removed.
  - `Poincare4D.B2S.expandedCollarCounterexample_holds` (`B2SCollarRebase.lean:135`): from *any* crossing `X`, explicitly builds a valid `D' : BoundaryData Z`, `S' : MorseState D'`, `C' : NativePair S'`, `X' : OneCrossing C'` with `C'.p ∈ closure D'.N`, proving **`¬ B2S7 D'`**.
- **Dependents:** `R15.H2.B2.S7`, `B2S3`, `B2S6`, `B2S8Eliminate`, `B2SReduce.b2_of_leaves` (`B2SReduce.lean:21`).
- **Recommended repair (smallest consumer-preserving change):** Add ONE field `critical_off_closure : Disjoint (Crit S) (closure D.N)` to `MorseState D` (or add `Disjoint (closure (range X.gamma)) (closure D.N)` to `OneCrossing C` and `Disjoint (Crit S) (closure D.N)` to `MorseState D` / `BoundaryData` compactness of `closure D.N` avoiding interior critical points). In `B2SReduce.b2_of_leaves`, every real `BoundaryData D` produced by `B2S1` has a genuinely small collar neighborhood `D.N` whose closure stays strictly near `Z.lower ∪ Z.side ∪ Z.upper` away from interior critical points, so `b2_of_leaves` and all `B2S4`/`B2S5`/`B2S8` proofs remain completely valid!

---

## DEFECT #6 — **[LEAD DECISION REQUIRED]** Row 3 compression two-sided `CompressionNormalTube` — PROVED EMPTY on literal `R2.Complement Q`

- **Offending interface:** Two-sided `CompressionNormalTube` / `row3CollaredNormalTube_of_extension` (from `lead_gpl_native_original_rounded_compression_homotopy`), asking for an open 4D Euclidean chart around every point of the marked Row 3 compression torus in `R2.Complement Q`.
- **Evidence theorems:**
  - `row3Rim_exists_resident`, `row3Torus_exists_no_open_chart`, `row3CollaredTube_extension_impossible`, `row3NormalTube_isEmpty`, `row3CollaredNormalTube_isEmpty` (`lead_gpl_native_original_compression_outward_tube/source/GPLRow3OutwardTube.lean:16-63`, commit `f7a65d381b`): for every second phase `w : S1`, there is a first phase `u` missing all outgoing attaching tubes, leaving a resident boundary point of `Complement Q` where invariance of domain forbids any open 4D Euclidean chart.
- **Dependents:** Row 3 compression rounding → `compressionCoreWindows_holds` → `R08.3.DUAL` (`a9Target`) → `theorem41Strong`.
- **Recommended repair (smallest consumer-preserving change):** Replace two-sided `CompressionNormalTube` by the one-sided inward rounding already started in unintegrated `20261118T200716Z/GPL-native-original-one-sided-row3-rounding` (using `row3InwardStripMap`), and confirm that `Row3WhitneyDual` (`R4DStatements.lean:75`) only requires an immersion into the interior/half-space atlas of `Complement Q` (or push the torus slightly inward into the interior before applying `globalDiskTransversality_holds`).

---

## DEFECT #7 — **[LEAD DECISION REQUIRED — HIGHEST LEVERAGE!]** `PlacementContractR3.RetainedGeometry.regular_eq` — Over-constrained & UNCONSUMED (36,000-line detour trigger!)

- **Offending frozen fields:** `RetainedGeometry.regular`, `regular_eq : regular = {x | ∃ c : OpenPartialHomeomorph (EuclideanHalfSpace 4) D.K, x ∈ c.target}`, `regularCharts`, `regularManifold`, `regular_chart_eq`, `retained_smooth` (`research/git_codex/lead_placement_contract_r3/source/PlacementGeometryR3.lean:107-116`), plus `SourcePlacement.smooth_regular` (`ControlledSBPlacementTargetR3.lean:24-25`).
- **Evidence:**
  1. `git grep` across the entire repository shows **ZERO downstream consumers** (`lead_joint_association`, `lead_beta_design`, `lead_beta_interior_conditions`, `lead_beta_sphere_bridge`, `lead_h45_design`, `lead_h456_migration`) ever read `.regular`, `.regularCharts`, or `.smooth_regular`.
  2. `lead_casson_actual_off_limit_smooth_atlas` (`b2497e89fa`) **already proved** a full smooth 4-manifold-with-boundary atlas on `offLimit := (D.q '' D.limitSet)ᶜ`. Proving `regular = offLimit` under `regular_eq` requires proving that **no collapsed end of an arbitrary branching Whitehead continuum** admits a 4D half-space chart (`ActualRegularEndFrontierChart.not_regular_end_of_no_frontier_chart` + `ActualUnaryFrontierIntrinsicObstruction.not_mem_unaryFrontier_three_chart`), which triggered **36,000+ Lean lines** and a **514-module Moise252 / Loop Theorem port** — and STILL only handles eventual unary trees conditionally!
  3. **Related route-guard obstruction (DEFECT #7a):** `ActualRootRimObstruction.actualRegion_no_relative_small_ball` & `actualRegion_no_relative_interior` (`lead_casson_actual_root_rim_obstruction/source/ActualRootRimObstruction.lean:87,103`, commit `c706c9d9d7`) prove no self-homeomorphism fixing the root normal rim pointwise can shrink canonical `ArbitraryTree.region` to arbitrarily small balls — confirming that shrinking belongs strictly inside `D.Retained` / `Beta`, not fixed-rim on `D.K`.
- **Dependents:** `R08.7.RETAINED` → `R08.T51` (`sourceTheorem51TargetR3`) → `R16.H4` & `R10`.
- **Recommended repair (smallest consumer-preserving change):** Replace `regular_eq` in `PlacementGeometryR3.lean:108` with `regular_eq : regular = (D.q '' D.limitSet)ᶜ` (or delete `regular`, `regularCharts`, `regularManifold`, `regular_chart_eq`, `retained_smooth`, and `SourcePlacement.smooth_regular` completely!). Since ZERO consumers touch `.regular` / `.smooth_regular`, every downstream file remains 100% valid, `RetainedGeometry` closes immediately (~300–600 L) from `lead_casson_actual_off_limit_smooth_atlas`, and **Lanes 23–29 (including Loop Theorem & Moise252) are terminated cleanly.**

---

## DEFECT #8 — **[LEAD DECISION: STOP & REDESIGN]** Refuted 2026-11-18 B7 Replacement Sub-Designs

Not defects in the original 2026-11-16 frozen statements, but **formally refuted 2026-11-18 replacement strategies** that consumed ~36,400 lines and must NOT be continued in Wave 2:

- **#8a — Factor-by-factor B7c roof $\pi_1$ comparison (`compareRight` bijective per child):**
  - *Evidence:* `compareRight_obstructed_by_winding` (`lead_b7_actual_positive_kink_child_meridian/source/B7MarkedWindingCriterion.lean:122`, 1-kink), `markedKernel_at_actual_anchor_of_zero` (`lead_b7_actual_child_root_core_inclusion`, 0-kink), and unintegrated `B7ArbitraryRootMeridian.lean:150` (`20261118T201026Z/B7-actual-arbitrary-count-root-meridian-winding`): **`¬ Function.Bijective (compareRight h41 G pin L a)` for EVERY finite signed kink count!** The depth-1 core meridian is nontrivial in `childExterior` alone and only dies in the global amalgamated pushout with the root positive boundary.
  - *Repair:* Abandon factor-by-factor bijectivity of `compareRight` / `principalPi1`; prove global meridian cancellation in the amalgamated pushout of `positiveExterior` and `childExterior`.
- **#8b — Piecewise / constant-scale B7 smooth rim-splice formula (`B7IdentityScale.rootMap`):**
  - *Evidence:* Six compiled local obstructions: `affineTrace_derivative_obstruction` (`lead_b7_actual_rounded_rim_germ`), `wideAgreementObstruction_holds` (`lead_b7_actual_rim_splice_off_seam_transition`), `replacedRoot_affine_excluded` (`lead_b7_actual_retained_smooth_root_scale`), angular-bend obstruction (`lead_b7_actual_angular_bend_repair`), `B7CylinderTie.localHeight_not_differentiable` + `local_inverse_obstruction` (`lead_b7_actual_native_cylinder_rim_transition`), and unintegrated `B7ParentTieConsumer.lean:51` (`20261118T200826Z/B7-actual-parent-cylinder-base-and-tie`, proving the equal-radius tie actually occurs at `R k`).
  - *Repair:* Abandon piecewise spliced coordinate formulas across the tie locus; realize the thinned parent & compressed child placement via a **smooth ambient collar isotopy** (diffeomorphism pushing the positive boundary inward smoothly inside `G.smoothStage`).

---

## DEFECT #9 — **[LEAD DECISION REQUIRED]** Cross-Revision Interface Drift (`PlacementContract` R1 vs R2 vs R3)

- **Offending mismatch:**
  - `lead_casson_actual_sb_defining_data` and `sourceTheorem51TargetR3` (`R08.T51`) produce **`PlacementContractR3.SBDefiningData`** and **`PlacementContractR3.SourcePlacement`**.
  - `lead_joint_association/source/JointAssociationTarget.lean:70,115` and `JointMeetingTarget.lean:113` consume **`PlacementContractR2.SourcePlacement`**.
  - `lead_beta_design/source/ActualBetaDecomposition.lean:20` consumes **`PlacementContract.SBDefiningData`** (R1!).
- **Dependents:** `R08.T51` → `R10.J.ASSOC` → `R10.J.MEETING` → `R10.B2` → `R10.B11` → `R16.H4.T3`.
- **Recommended repair (smallest consumer-preserving change):** Write one ~150-line adapter module (in the same Wave-2 scope as DEFECT #7) providing `PlacementContractR3.SBDefiningData T → PlacementContract.SBDefiningData T` and `PlacementContractR3.SourcePlacement G → PlacementContractR2.SourcePlacement G` (or unify all three files to R3 before any Row 10 worker launches).
