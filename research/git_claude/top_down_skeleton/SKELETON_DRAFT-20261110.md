<!-- DRAFT by a read-only survey agent (2026-11-10), commissioned by the lead. NOT verified line by line.
     Evidence markers are the agent's own: [S] statement read in source, [R] declaration located, content from a report.
     The lead's checked corrections and decisions are in SKELETON_NOTES.md next to this file.
     Not claimed: any proof. The original theorem is INCOMPLETE. -->

# Top-down conditional skeleton for `product` (Freedman 1982 §10, Theorem 10.3)

Read-only survey of 2026-11-10; nothing was edited or compiled. Evidence markers: **[S]** = I read the Lean statement and its `theorem … :=` in the source; **[R]** = I confirmed the declaration exists at the cited line, but its content is taken from that scope's REPORT/HANDOFF.

## 0. Findings that change the picture

1. **The top of the chain is already formalized, on branches other than `integration` and `agent/claude`.** The earlier survey's claim that nothing derives the product from named hypotheses is wrong outside `integration`.
   - `sameWBareProductOfExhaustionTarget_holds` [S] proves `CompatibleExhaustionHomeomorphs (CappedCylinder U) (P × unitInterval) → Nonempty (CappedCylinder U ≃ₜ P × unitInterval)`. It is at `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/proper_exhaustion_product/source/ProperExhaustionProduct.lean:140` (commit `10df0444e`, only on `agent/claude-q`).
   - `compactBlockStageTarget_holds`, `sameWBareProductCore` and the conditional endpoint `poincare_of_actual_compact_block_charts_core` [S] reduce the theorem to one named Prop, `ActualCompactBlockCharts p U`. They are at `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/compact_block_stage_gluing/source/CompactBlockStageCore.lean:192`, `:198` and `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/compact_block_stage_gluing/source/CompactBlockStageConsumer.lean:42` (commit `0c889a468`, only on `agent/codex-4`).

2. **Three consumer-first plans for §10 already exist (2026-10-22), written against the paper's text.** None is on `integration`.
   - `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/proper_hcob_blueprint_plan/PLAN.md` covers pp. 442–451 (nodes B0, B1, B2, Spec5, D0, T_B, X1, X2, T_X, C1–C3, Q1–Q3).
   - `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/det_lane_plan/PLAN.md` has nodes N, V, A, G/T, CH, D, C, Q.
   - `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/normalization_lane_plan/PLAN.md` has nodes E0–E4, R, L, T, QN, A0.
   - The paper's text is local: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`, lines 3263–3904 (printed pp. 435–451).

3. **The frozen endpoint cannot consume a product proved from the existing Morse data.** Its binder is `∀ U c, … → product`, and its own proof picks `U` from `exists_actual_W_package`. Every producer below instead yields an existential `U` (`exists_original_countable_morse_decomposition : ∃ c hc U, Nonempty (OriginalRealization U)`). A sibling terminal is needed (node H9); all its ingredients exist.

4. **Every Morse, level, sphere, incidence and cancellation theorem on the actual W is stated for the proper exhaustion `g`.** `OriginalMorseData U g f₀ f₁` has compact sublevels and `g` increasing inward at both ends. From p. 443 on, Freedman's handle structures are relative structures on compact triads `(B; ∂⁻B, ∂⁺B)`. No Lean object for such a triad exists.

5. **Ledger rows 6, 7 and 11 do not concern a middle level of W.** Their packets are either generic over an arbitrary smooth 4-manifold `X`, or applied inside the Casson tower model (`T : LevelTree`, `ieSet T v`) towards Lemma 4.2. Nothing is applied to a level of W.

6. **The ledger has no row for two of Freedman's steps.** These are the blueprint (blocks, slabs, Specifications 0–5, pp. 443–447) and the Whitney towers in the middle levels (Lemmas 10.1, 10.2, Theorem 10.1, pp. 436–450). The end improvements (pp. 440–442) are hidden inside row 13.

## 1. Inventory

### 1.1 The 5-manifold

| Object | Definition | Where |
|---|---|---|
| `CappedCylinder U` | `{z : X × unitInterval \| z.2 < 1 ∨ z.1 ∈ U}` | `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/Freedman/Proper/StandardCappedCylinder.lean:20` |
| `bottom U`, `top U` | `x ↦ (x,0)` on `X`; `x ↦ (x,1)` on `U` | same file, `:24`, `:29` |
| smooth structure, boundary | `cappedChartedSpace`, `isManifold_capped`, `boundary_eq_ends`, `disjoint_ends`, `side_boundary_empty` [S] | `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/Freedman/Proper/CappedBoundary.lean:24`, `:32`, `:39`, `:57`, `:65` |
| `CappedEndEquivalences U` | each end inclusion has a proper homotopy inverse with proper homotopies | `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/Freedman/Proper/ActualWPackage.lean:20` |
| `SimplyConnectedAtInfinity X` | every compact `K` has a compact `L ⊇ K` such that loops outside `L` contract outside `K` | `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/EndNeighborhoods.lean:117` |
| how `U` arises | interior of a closed embedded chart 4-disk of `P = {p}ᶜ`: `exists_actual_proper_capped_cobordism`, `exists_actual_W_package` [S] | `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/Freedman/Proper/ActualProperCobordism.lean:38`; `ActualWPackage.lean:41` (same directory) |

This W is the cobordism of Freedman's Corollary 1.2 (p. 366).

### 1.2 What exists on W

All rows are about the actual `CappedCylinder U` unless marked MODEL.

| Structure | Most advanced theorem | Scope of the statement |
|---|---|---|
| Proper Morse function, end control, countable attachment | `exists_original_countable_morse_decomposition` [S], with `structure OriginalRealization U`: `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/actual_original_countable_morse_decomposition/OriginalCountableMorseDecomposition.lean:83`, `:22` | Type 0 only. Gives `function`, `data : OriginalMorseData`, `exhaustion n = {g ≤ level n}`, `control : StepControl …`, both proper strong deformation retractions, `realization : actualColimit … ≃ₜ W`. |
| Shape of the Morse data | `OriginalMorseData` [S]: `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/actual_countable_morse_supplier/ActualMorseInputs.lean:22` | `g` proper with compact sublevels, Morse in three strata (interior, `f₀` on bottom, `f₁` on top); product forms `g = f₀ + t` near bottom and `g = f₁ + (1−t)` near top. |
| Initial end control (the conditions y₁…y₄ of p. 440) | `StepControl` [S]: `/Users/zeng/Lean4D-worktrees/integration/research/parallel_codex/proper_end_exhaustion/ControlledExhaustion.lean:20` | Five conditions, both whole-time deformations and three loop families. |
| Indices 2 and 3 only | **No.** Finite index ordering in one boundary-regular window: `exists_original_native_relative_index_ordering` [R], `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/original_native_relative_index_ordering/OriginalNativeRelativeIndexOrdering.lean:83`. Conditional 2/3 normalization from a selected pair family with a coverage hypothesis: `mixedMorse23Target_holds` [R], `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/mixed_cancel_morse23/source/MixedMorse23Final.lean:19` | Interior critical points of `g` only. Pair selection and coverage are inputs. |
| Low-index pair cancellation of `g` | `nativeCancelPairStripTarget_holds` [R], `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/native_cancel_pair_strip_final/source/NativeCancelPairStripFinal.lean:19`; countable version `cancelOriginalMorseTarget_holds` [R], `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/cancel_original_morse_data/source/CancelOriginalMorseFinal.lean:25` | Function-level; keeps `OriginalMorseData`. |
| Level sets | `exists_actual_full_level_smooth_structure` [S]: `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/actual_regular_middle_level_smooth/ActualFullLevelSmoothStructure.lean:91` | `FullLevel U g c` is a smooth 4-manifold whose boundary is its trace on the two ends, at three-stratum regular `c`. |
| Level bands, flows | `exists_original_morse_framed_band_transport` [S]: `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/actual_framed_sphere_transport/ActualFramedBandTransport.lean:106`. Gradient dynamics `exists_original_smooth_native_gradient_dynamics`: name taken from `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/native_relative_critical_swap/REPORT.md`; declaration not located by me | Regular bands of `g`. |
| End neighbourhoods and compact shells | `CofinalFamily R`, `exists_original_nested_cofinal_kernel_control` [S]: `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/actual_cofinal_finite_augmentation/source/CofinalFiniteAugmentation.lean:23`, `:211`. `actual_shell_frontier`, `actual_adjacent_shell_pair_atlas` [S]: `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/actual_proper_next_stage/source/ActualShellBoundary.lean:30`, `:46` | Closed nested tails with compact complement closures, one-step π₀ kernel control at both ends, compact shells with a topological pair atlas at every frontier point. |
| π₁ of sublevels | `actual_finite_high_slab_pi1` [R], `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/actual_finite_high_slab_pi1/ActualFiniteHighSlabPi1.lean:21`; `exists_original_high_native_stage_pi1` [R], `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/original_high_native_stage_pi1/OriginalHighNativeStagePi1.lean:23` | Inclusion-induced π₁ across slabs with interior indices ≥ 3. Not π₁ of a level. |
| "two-handle / three-handle charts" | scopes `two_handle_*`, `three_handle_*` under `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/` (namespace `LashofThreeHandleGeometry`) | These belong to the smoothing lane, not to handles of W. |

### 1.3 The middle level and the spheres

There is no object for Freedman's middle level `N` of a block `B_i` (p. 448) or `M_i` of `X_i` (p. 449). What exists is for levels of `g`:

- **Level component.** `LevelComponent U g c v₀`, `ComponentEnvironment`, `actualDETComponentTarget_holds` [S]: `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/actual_det_level_component/source/ActualDETComponentTarget.lean:16`, `:25`, and `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/actual_det_level_component/source/ActualDETLevelComponent.lean:97`. Simple connectivity is a named open Prop, `ActualWorkingComponentSC`, at `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/actual_whitney_circle_filling/source/ActualWhitneyCircleConsumer.lean:50`.
- **Spheres.** Belt and attaching spheres of the index-2 and index-3 critical points of `g`, with normal frames and tubes, in one regular level (the band-transport theorem above). An adjacent pair placed in one level: `cp2Target_holds`, `cp3Target_holds` [R], `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_common_level_pair/source/ActualCommonLevelPair.lean:88` and `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_common_level_pair/source/ActualCommonLevelComponent.lean:88`. The no-critical-value gap `AdjacentGap` is an input.
- **Intersections.** Finiteness under an assumed transversality: `finite_transverse_sphere_intersection` [R], `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/transverse_sphere_intersections/FiniteTransverseSphereIntersections.lean:34`.
- **Intersection numbers.** `tubeIncidenceDegree` at `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/actual_original_homological_incidence/source/HomologicalIncidenceTarget.lean:24`. `actual_original_signed_matrix` [R] at `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/actual_original_signed_matrix/source/OriginalSignedMatrixMain.lean:59`: the adjacent-stage boundary entry equals `rowSign · columnSign ·` that degree.
- **Whitney circle.** In a simply connected ambient, two clean arcs give an embedded circle with a continuous filling: `whitneyCircleCoreTarget_holds`, `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/actual_whitney_circle_filling/source/WhitneyCircleFilling.lean:67`. Clean arcs on two injective spheres: `cleanSphereSheetArcsTarget_holds`, `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/clean_sphere_arcs/source/CleanSphereSheetArcs.lean:50`.
- **Names from your list that live in the tower model, not in W.** `OriginalSingleTorusIncidence`, `twoLiftOpposingLedgerTarget_holds`, `truncC3Map` (`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_truncated_third_core_incidence/HANDOFF.md`). `lowSpineComplementPi1Target_holds` [R] (Lemma 4.1, p. 387): `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_low_spine_complement_pi1/source/CollarInj.lean:195`. `originalControlledImmersionTarget` [S] quantifies `T : LevelTree`, `w : Vertex T 2`: `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/actual_original_controlled_immersion/source/OriginalImmersionTarget.lean:23`.
- **Not found** (narrow search of the formal library and the research trees): any Lean definition of π₁-negligibility, geometric dual spheres, a Whitney tower, intersection numbers over ℤ[π₁], or a main section.

### 1.4 Casson handles (all MODEL)

| Object | Where | Proved |
|---|---|---|
| `InfiniteCorrected.BlockUnion T` and `homeomorph T : BlockUnion T ≃ₜ Complement T` [S] | `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/Freedman/Casson/TreeRealization/InfiniteCorrectedBlockQuotient.lean:19`, `:77` | Quotient of the kinky blocks, identified with a standard root handle minus the cap limit set. |
| Finite corrected stages `Stage T n` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_corrected_infinite_casson/source/CorrectedFiniteStagesCore.lean:101`, and `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_corrected_infinite_casson/source/CorrectedColimit.lean:69` [R] | Closed embedded in `BlockUnion T`, which is their colimit. |
| C⁰ atlas of `Stage T N` | `finiteStageAtlasTarget_holds` [R], `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_finite_stage_atlas/source/FiniteStageAtlas.lean:28` | Topological 4-manifold with boundary `retainedStageBoundary T N`. Terminal circles and open tubes are in the sibling scopes `actual_terminal_attaching_circles`, `actual_terminal_open_tubes`; negative-sign ports have a proved zero-time collision. |
| `candidate_cassonHandle_standard` [S] | `/Users/zeng/Lean4D-worktrees/integration/research/core_casson_target/CandidateTargets.lean:88` (with `CandidatePairStandard` at `:75`) | A `def … : Prop`, unproved: `∀ T, NoTerminalVertices T → ∃ h : CandidateCassonSpace T ≃ₜ StandardOpenHandle T, h '' range (attachingMap T) = range (standardAttachingMap T)`. `CandidateCassonSpace T` is a subset of the raw `InfiniteBranchingPlumbingTower.Limit T`, not of `BlockUnion T`. |
| Reduction to it | `cassonPairReduction : ∀ T, CompactifiedBetaData T → CandidatePairStandard T` [R], `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/casson_pair_reduction/source/CassonPairReduction.lean:348` | Conditional. |
| Consumer form for §10 | `ModelTowerStandard`, `SixStageTarget`, `TowerIn`, `HandleThrough`, and the proved transport `handleThrough_of_modelTowerStandard` [S]: `/Users/zeng/Lean4D-worktrees/integration/research/git_claude/statements/TowerConsumer.lean:82`, `:90`, `:102`, `:109`, `:115`. `KinkyImmersion`, `K0Statement`: `/Users/zeng/Lean4D-worktrees/integration/research/git_claude/statements/K0Statement.lean:67`, `:103` | Statements only, on the raw `FiniteBranchingPlumbingTower.Stage T m`. |

### 1.5 Cancellation

| Statement | Where | Hypotheses |
|---|---|---|
| `domeAbsorptionTarget_holds`, `standardCancellingPairTarget_holds`, `standardPair_product` [R] (MODEL) | `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/geometric_23_cancellation/source/Geometric23Cancellation.lean:112`; `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/geometric_23_cancellation/source/StandardPairModel.lean:370`, `:378` | None. Explicit model in ℝ²×ℝ²×ℝ with one transverse point. |
| The same in the reference handle vocabulary (MODEL) | `cp2Target_holds`, `cp3Target_holds` [R], `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/reference_23_pair_model/source/ReferencePairModel.lean:680`, `:687` | None. |
| `relativeCancellationAssemblyTarget_holds` (ACTUAL W, one pair) [S for the binder and the ψ/Ψ inputs] | `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_relative_cancellation_assembly/source/RelativeCancellationAssembly.lean:55`; target at `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_relative_cancellation_assembly/source/RelativeCancellationAssemblyTarget.lean:55` | Inputs: an index-2 point at `c₂` and an index-3 point at `c₃` of `g` with `AdjacentGap`; a compactly supported, end-fixing `ψ : FullLevel ≃ₜ FullLevel` whose moved attaching sphere meets the belt sphere in one point (target lines 117–128); an isotopy `Ψ` from the identity to `ψ` (lines 288–294); `hsingle2`, `hsingle3`, a lower gap. Output: `SublevelSpace g (c₃ + b/4) ≃ₜ C₂.scales.cut.lowerSet`, each end kept as a set, identity below one threshold. |
| `actualAdaptedWhitneyMoveFinal` (generic `X`) [S] | `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/actual_adapted_whitney_move/source/ActualAdaptedWhitneyMoveConsumers.lean:3`; target at `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/actual_adapted_whitney_move/source/AdaptedWhitneyMoveTarget.lean:18` | A smooth adapted chart `c` (both directions `ContMDiffOn`) in which the two sheets are the standard model. Output: a compactly supported smooth ambient isotopy removing exactly the two points. |

### 1.6 Proper infinite assembly

- `CompatibleExhaustionHomeomorphs X Y` and `properExhaustionProductTarget_holds` [S]: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/proper_exhaustion_product/source/ProperExhaustionProductTarget.lean:35` and `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/proper_exhaustion_product/source/ProperExhaustionProduct.lean:134`. Nested `K n` with interiors covering, `L n` with interiors covering, and `e (n+1) = e n` on `K n` give `X ≃ₜ Y`.
- `CompactBlockCharts X Y` [S]: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/compact_block_stage_gluing/source/CompactBlockStageTarget.lean:23`. Compact blocks `B i`, `C i`, charts `B i ≃ₜ C i`, overlap equality, the incidence `chart i x ∈ C j ↔ x ∈ B j`, both finite-union interior covers. `CompactBlockCharts.exhaustion` (`CompactBlockStageCore.lean:148`, same directory) turns it into the structure above.
- `exists_homeomorph_of_locallyFinite_closed_covers` [S] (on `integration`): `/Users/zeng/Lean4D-worktrees/integration/research/git_claude/locally_finite_pasting/LocallyFinitePasting.lean:238`. Locally finite closed covers and overlap-compatible pieces, with their inverses, paste.

## 2. The skeleton

Notation: `P : Type` is the smooth punctured manifold, `U : Opens P`, `W := CappedCylinder (U : Set P)`, `R : OriginalRealization U`. `V`, `V′` are Freedman's two ends. Text between `--` is commentary; **NEW** means the definition does not exist.

### H0. Proper Morse exhaustion with end control. PROVED

Freedman p. 440 (start of the proof).

```lean
theorem exists_original_countable_morse_decomposition {M : Type} … (h : M ≃ₕ Sphere4) (p : M) :
    ∃ c, … ∃ hc, … ∃ U : Opens ({p}ᶜ : Set M), Nonempty (OriginalRealization U)
```

`W_n` is the closure of the complement of `R.exhaustion n`. Limits: Type 0 only; `U` is existential.

### H1. Improved ends (improvements 1–5). PARTIAL

Freedman pp. 440–442.

```lean
def ImprovedEnds (R : OriginalRealization U) : Prop :=            -- NEW statement
  ∃ F : CofinalFamily R,                                          -- EXISTS
    -- (1) no compact component of physicalTail F n
    -- (2) π₀(end ⁻¹' physicalTail F n) → π₀(physicalTail F n) bijective, both ends
    -- (3) π₁(physicalTail F n, each end trace) = 0               -- NEW predicate
    -- (4) H₂(physicalTail F n, ∂⁻ n; ℤ) = 0, with ∂⁻ n := frontier ∪ (top or bottom trace by parity)
    -- (5) every component of frontier (physicalTail F n) simply connected
    -- (0) frontiers are neat smooth compact 4-submanifolds; StepControl holds for consecutive tails
```

- **Exists.** `CofinalFamily`, closed nested cofinal tails, compact shells with a topological frontier atlas (§1.2). For (1): `original_closed_compact_component_deletion` [R], `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/actual_closed_compact_component_deletion/ActualClosedCompactComponentDeletion.lean:79`. For the injectivity half of (2), in pro form: `exists_original_finite_pi0_augmentation` [R], `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/original_finite_pi0_augmentation/source/OriginalFinitePi0Augmentation.lean:156`.
- **Missing.** Levelwise π₀ bijections, and (3), (4), (5) entirely. No back-and-forth handle exchange is formalized (`/Users/zeng/Lean4D-worktrees/integration/research/git_codex/actual_relative_exchange_next_spec/REPORT.md`). A smooth structure on the improved frontiers: not determined; `/Users/zeng/Lean4D-worktrees/integration/docs/PROOF_DAG.md:9` says rounding is still separate.

### H2. Blueprint: blocks, slabs, Specifications 0–5. MISSING

Freedman pp. 443–447, Diagram 10.6.

```lean
structure RelTriad (U : Opens P) where                            -- NEW
  carrier lower upper side : Set (CappedCylinder (U : Set P))     -- compact, with ∂ = lower ∪ side ∪ upper
structure Rel23Presentation (Z : RelTriad U) where                -- NEW
  -- finitely many 2- and 3-handles on a collar of Z.lower, a middle level N (compact 4-manifold),
  -- ascending spheres a j and descending spheres d k in N, and ∂ : C₃ → C₂ equal to the pairing
def Blueprint (E : ImprovedEnds R) : Prop :=                      -- NEW
  ∃ (z B X : ℕ → RelTriad U) (slabs …),
    Spec0 ∧ Spec1 ∧ Spec2                                         -- incidence of Diagram 10.6, slab and side products
    ∧ Spec3    -- π₁(∂⁺B i) ≅ π₁(B i) ≅ π₁(∂⁻B i); 2/3 presentation of B i with ∂ = 0;
               -- its C₃ basis is a basis of H₃(W_i, ∂⁻W_i; ℤ)
    ∧ Spec4    -- X i = z i minus B i, with a 2/3 presentation and both π₁ isomorphisms
    ∧ Spec5    -- three families of inclusions of compact 4-manifolds, each seven-fold zero on π₁
```

Nothing exists. The codex-4 plan's rows B0, B1, B2, Spec5 and its `SevenDeath` sketch are the only prior decomposition.

### H3. Whitney towers in the middle levels. MISSING

Freedman pp. 448–450; Lemma 10.1 (p. 436), Theorem 10.1 (p. 438; its proof is Theorem 3.2, p. 383), Lemma 10.2 (p. 448).

```lean
def BlueprintTowers (Bp : Blueprint E) : Prop :=                  -- NEW
  -- (a) in each B i: Casson moves in N^{1/7} make {d} ∪ {a} π₁-negligible (Lemma 10.2, then Lemma 10.1);
  --     then pairwise disjoint π₁-negligible towers 𝒯 : TowerIn (N i ¹) T 5 pair ALL points of d ∩ a
  -- (b) in each X i: push the complexes K⁺ i, K⁻ (i+1) to M i ¹; the ℤ-pairing of {A} and {D} is
  --     nonsingular; handle passes make it δ; towers 𝒯′ : TowerIn (M i ²) T′ 5 pair the excess points
  -- every tower is attached along a Whitney circle with the Whitney framing
```

`TowerIn` exists. Everything else needs new definitions (§3 item 3). The nonsingularity in (b) is the `W × I` argument of p. 450.

### H4. A flat framed 2-handle through every tower. OPEN

Freedman pp. 438, 450; Theorem 5.1 (p. 393) and Theorem 1.1 (p. 361).

```lean
-- EXISTS, statements only:
def ModelTowerStandard (T : LevelTree) (m : ℕ) : Prop             -- TowerConsumer.lean:82
def HandleThrough (W : TowerIn N T m) : Prop                      -- TowerConsumer.lean:109
theorem handleThrough_of_modelTowerStandard …                     -- TowerConsumer.lean:115, PROVED
-- H4 := (∀ T, ModelTowerStandard T 5)        -- H_51 composed with H_std, model level
--     ∧ (K0Statement for each middle level)  -- turns a geometric tower into a TowerIn
```

`H_std` is your single node. Its only frozen form is `candidate_cassonHandle_standard`, on the raw limit. No Lean statement of Theorem 5.1 or Theorem 4.4 on embedded towers exists; the reembedding lane froze one first leaf, `actualBlockMappingCylinderTarget`, and it is unproved (`/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_reembedding_contract/HANDOFF.md`).

### H5. The deferred topological Whitney isotopy. PARTIAL (local model)

Freedman pp. 442–443, 450–451.

```lean
def GrandWhitneyIsotopy (Bp) (𝒯) : Prop :=                        -- NEW
  -- for every N i ¹ and M i ²: a compactly supported isotopy Ψ of homeomorphisms of the level,
  -- supported near the handle cores and fixing the level's boundary, after which
  -- #(ψ (D k) ∩ A j) = δ k j single transverse points, and the 3-handles of B i, B (i+1)
  -- miss the 2-handles of B i, B (i+1)
```

The exact input shape for one pair already exists as the `ψ`/`Ψ` hypotheses of `relativeCancellationAssemblyTarget` (§1.5). The local move exists only for a smooth adapted chart; a flat handle gives a topological chart.

### H6. Exchange and topological cancellation: every `Z_i` is a product. PARTIAL

Freedman p. 451.

```lean
def ChunkProducts (U : Opens P) : Prop :=                         -- NEW
  ∃ Z : ℕ → RelTriad U,   -- Z i = z i minus the 3-handles of B i, plus those of B (i+1) upside down
    ∀ i, ∃ e : (Z i).carrier ≃ₜ (Z i).lower × unitInterval,
      (∀ x (hx : x ∈ (Z i).lower), e ⟨x, _⟩ = (⟨x, hx⟩, 0)) ∧ …   -- product on side, upper ↦ level 1
```

Exists: the model product, and the conditional one-pair theorem on W in the `g` vocabulary (§1.5). Missing: the exchange, several pairs at once, and the statement on a triad.

### H7. Following product lines. MISSING

Freedman p. 451, last sentence: the global product is obtained by following the chunk products, "never through more than two Z_i's" (Freedman 1982, p. 451).

```lean
theorem compactBlockCharts_of_chunkProducts :                     -- NEW
    ChunkProducts U → Nonempty (CompactBlockCharts (CappedCylinder (U : Set P)) (P × unitInterval))
```

Pure point-set topology. Tools that exist: `domeAbsorptionTarget_holds`, `CompactBlockCharts`, `Homeomorph.ofLocallyFiniteClosedCover`.

### H8. Block charts give the homeomorphism. PROVED (not on `integration`)

```lean
CompactBlockCharts X Y → CompatibleExhaustionHomeomorphs X Y      -- CompactBlockCharts.exhaustion, Core:148
CompatibleExhaustionHomeomorphs X Y → Nonempty (X ≃ₜ Y)           -- properExhaustionProductTarget_holds
```

### H9. Terminal for the existential `U`. MISSING (small)

```lean
theorem poincare_of_originalRealization_product                   -- NEW
    (solve : ∀ (P : Type) […] (U : Opens P), OriginalRealization U →
        Nonempty (CappedCylinder (U : Set P) ≃ₜ P × unitInterval))
    {M : Type u} […] (h : M ≃ₕ Sphere4) : Nonempty (M ≃ₜ Sphere4)
```

Ingredients, all existing [S]:
- `poincare4d_of_type0`: `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/universe_topological_reduction/PoincareUniverseLift.lean:21`
- `endRespectingProduct_of_unmarked`: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/Freedman/Proper/BoundaryEndAdapter.lean:146`
- `capToBaseOfProduct`: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/Freedman/Proper/ActualProductConsumer.lean:33`
- `R.cap_euclidean`
- `nonempty_homeomorph_sphere_of_euclidean_puncture`: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/Endpoints.lean:22`

### 2.1 The chain and what is formalized

```text
H0 ─► H1 ─► H2 ─► H3 ─┐
                      ├─► H5 ─► H6 ─► H7 ─► H8 ─► product for R's U ─► H9 ─► theorem
        H4 (H_51 + H_std + K0) ─┘
```

| Implication | Formalized? |
|---|---|
| H8 | Yes: `compactBlockStageTarget_holds`, `properExhaustionProductTarget_holds` |
| `ActualCompactBlockCharts` ⟹ theorem, in the `∀ U` form | Yes: `poincare_of_actual_compact_block_charts_core`. Not usable with H0's `U` until H9 exists. |
| model standardness ⟹ handle through an embedded tower (inside H4) | Yes: `handleThrough_of_modelTowerStandard` |
| H5 + H6 for one adjacent pair of `g` | Yes, conditionally: `relativeCancellationAssemblyTarget_holds` |
| local Whitney move from a smooth adapted chart (inside H5) | Yes: `actualAdaptedWhitneyMoveFinal` |
| H0→H1, H1→H2, H2→H3, H3+H4→H5, H5→H6 on triads, H6→H7, H9 | No |

### 2.2 Ledger rows against the nodes

| Node | Ledger rows |
|---|---|
| H0 | 2, 4 |
| H1 | part of 13 |
| H2, H3 | none |
| H4 | 5, 8, 9, 10; rows 6 and 7 feed it through §4 |
| H5 | 11 |
| H6 | 12 |
| H7 | part of 13 |
| H8 | 13 (done) |
| H9 | 14 |

## 3. The five missing definitions or statements, ranked

1. **`RelTriad` and `Rel23Presentation`.** A compact triad in W with marked lower, upper and side faces, and a relative 2/3-handle presentation with its middle level and its ascending and descending spheres. H2, H3, H5 and H6 cannot be stated without it.
2. **The end predicates and `ImprovedEnds R`.** Relative π₁ of a tail modulo an end trace, `H₂`/`H₃` of a pair with ℤ coefficients, π₁ of a frontier, a smooth neat frontier. Only the π₀ part has Lean vocabulary today.
3. **Tower-existence vocabulary.** π₁-negligible family with geometric duals, Whitney circle with its framing, a tower attached along it, the six-fold π₁-death chain, intersection numbers over ℤ and ℤ[π₁], complexes with a main section. Then the statements of Lemma 10.1, Lemma 10.2 and Theorem 10.1 (= 3.2).
4. **The topological Whitney move from a threaded handle.** A statement from `HandleThrough 𝒯` plus the Whitney framing to the `ψ`/`Ψ` shape that `relativeCancellationAssemblyTarget` consumes. It needs a `≃ₜ` version of `actualAdaptedWhitneyMoveTarget`.
5. **`ChunkProducts`, the statement H7, and the terminal H9.** These fix where the chain ends.

## 4. Design risks

1. **Quantifier mismatch (`∀ U` against `∃ U`).** See H9. Proving the `∀ U` binder would need the end-fixed deformations and the Morse data for an arbitrary `U`; the producers choose their own.
2. **Exhaustion direction against block-relative direction.** The type obstruction is already recorded in `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_working_level_sc_contract/TRIAD_CONTRACT.md`. A possible bridge: for a slab `g⁻¹[a,b]`, with one end and the lower frontier as `∂⁻`, the handles relative to `∂⁻` are the interior critical points plus the critical points of `g` on the other end. I did not check this against Diagram 10.6 or the slab conventions; treat it as a question to settle before freezing item 1 of §3.
3. **Model against actual, and two models.**
   - `candidate_cassonHandle_standard` is on the raw `Limit T`; your plan's N1 names the corrected `BlockUnion T`; `ModelTowerStandard` uses the raw `Stage T m` with the corrected root marking.
   - The raw/corrected comparison is an open question in `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_geometric_control_contract/REPORT.md`.
   - No theorem places any tower in a level of W.
4. **`ModelTowerStandard` may be too strong.** It asks for a closed embedding of the compact handle that matches the whole closed attaching torus; Theorem 1.1 gives an open handle. The file header records that Codex's review challenged the framing of the tower target.
5. **Smooth against topological.** The existing Whitney move is smooth. After the isotopy the handle structure is only topological, so H6 must be stated with `≃ₜ`; `relativeCancellationAssemblyTarget` already is.
6. **Homology.** Lemma 10.2 needs Lefschetz duality with ℤ and ℤ/p coefficients on a compact 4-manifold with boundary, and the pairing of p. 450 needs the six-dimensional argument or a replacement. The reference library's duality files are three-dimensional by name (for example `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Homology/PuncturedLefschetzDuality.lean`). Adequacy not determined.
7. **Orientation.** Theorem 10.1 needs an oriented ambient, and `K0Statement` requires `Orientable`. Orientation exists only for levels of `g`, as a milestone I did not open.
8. **Branch fragmentation.** H8, the model and one-pair cancellations, the level component and the three plans are on `agent/claude-q`, `agent/codex-4`, `agent/codex-3`, `agent/codex-2`. Their build environments point into those worktrees.
9. **Not determined.** Whether any blueprint work was done after 2026-10-22 (none found by scope name in the five codex worktrees and `claude-q`); whether Theorem 3.2 has any Lean statement (none found).

### Critical Files for Implementation

- `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/actual_original_countable_morse_decomposition/OriginalCountableMorseDecomposition.lean`
- `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/compact_block_stage_gluing/source/CompactBlockStageTarget.lean`
- `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/proper_hcob_blueprint_plan/PLAN.md`
- `/Users/zeng/Lean4D-worktrees/integration/research/git_claude/statements/TowerConsumer.lean`
- `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_relative_cancellation_assembly/source/RelativeCancellationAssemblyTarget.lean`
