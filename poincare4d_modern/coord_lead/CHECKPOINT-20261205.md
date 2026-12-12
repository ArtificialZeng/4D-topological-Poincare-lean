> **Historical Snapshot (Superseded on 2026-12-08 — `ROOT READY`):** This dated checkpoint/handover reflects an intermediate milestone during development. The 4D topological Poincaré theorem was **unconditionally proved and clean-room kernel-verified (`ROOT READY`) on 2026-12-08** in [`Poincare4DModern/Final/Poincare4DTopological.lean`](../Poincare4DModern/Final/Poincare4DTopological.lean). See [`../../README.md`](../../README.md), [`../../STATUS.md`](../../STATUS.md), and [`../coord_lead/W2/CLAUDE_GATE_RESULTS.md`](../coord_lead/W2/CLAUDE_GATE_RESULTS.md).

# CHECKPOINT 2026-12-05 — Lean formalization of the 4D topological Poincaré theorem (tree `poincare4d_modern`)

Written by the lead (Claude) for whoever restarts this project: a different model, with no memory of the sessions
that produced it. Everything needed to restart is in this file or in a file it names.
Section 13 ("Final state of the lanes") was written last, after every supervised worker had stopped.

## 1. Where the project stands, in one paragraph

**The theorem is OPEN.** No unconditional Lean proof of the 4D topological Poincaré theorem exists here. What
exists is a machine-checked CONDITIONAL reduction: the exact frozen statement follows from **7 named propositions**
that are not proved (section 4). Two of the five top-level items are closed and gated (the final wiring and Step 2 of
the proper h-cobordism layer). On the project's fixed ruler (section 10) the state is **about 54% (54–62%)**; the
headline is the lower number. The project was paused on 2026-12-05 by the user's instruction
("所有的subagent停下来后，就暂停该项目吧。写好checkpoint，方便后续其他模型重启"): no worker was force-stopped, none is
resumed after its current run.

A conditional reduction is never to be reported as the theorem. A lane's report is never to be reported as a
result: only what passed the lead's gate (section 8) counts, and section 6 lists what did not.

## 1a. WARNING: three unsupervised workers kept running after the pause

By the user's later instruction (2026-12-05 about 14:45Z: "fab想跑就跑吧，但你的监督工作停止 … 你的监督工作在所有的子agent规约后就停止
（除了这个假的三个fab）") the helper lanes **FAB1, FAB2, FAB3 were NOT stopped**. They continue without a lead and
without a gate (tmux socket `p4dfab`, sessions `fab1`/`fab2`/`fab3`; Claude Code through a third-party relay; no
thinking budget; unverified model). Consequences for whoever restarts:

1. **The working tree changed after the snapshot commit of section 13.** The snapshot is the lead's last view.
2. Everything a FAB lane wrote after the lead's last gate is **NOT GATED AND NOT TRUSTED**: files containing `_FAB<n>_`
   or `FAB<n>` in their name, `Accept/FAB<n>.lean`, `coord_lead/W2/FAB<n>/**`, and their appended notes in
   `coord_lead/W2/INTERFACE_NOTES.md` (anything after the entry "decision 18a" that is not signed `## LEAD`).
   Their reports ("compiled", "proved", "CLOSED") are claims. Gate each file before using it: object fresh, closure
   walk (`gate.sh` / `gate_oai.sh` / `gate_file.sh`), statement compared with the adopted one, non-vacuity.
3. **First check whether they stayed inside their write domain.** Allowed: the paths of item 2. Compare the tree
   with the snapshot commit (section 13), e.g. from the main checkout `..`:
   `GIT_INDEX_FILE=/tmp/chk.idx git read-tree <snapshot>` then
   `GIT_INDEX_FILE=/tmp/chk.idx git diff --name-status -- poincare4d_modern` (or `git diff --no-index` against a
   checkout of the snapshot). Every changed or deleted path that is not in their write domain is a violation: restore
   it from the snapshot before trusting any gate. Check the frozen hashes of section 2 in particular, and that
   `Accept/{P1A,P1B,DET,S1B,S2,S3,P1C}.lean`, `Final/Frontier_FR.lean`, `coord_lead/W2/FRONTIER.md`,
   `coord_lead/tools/**` and `lakefile.toml` are byte-identical to the snapshot.
4. **`FRONTIER.md`, the list of 7 residuals and every progress number in this file are valid only as of the lead's
   last gate (section 13).** Nothing a FAB lane says changes them until it is gated.
5. A FAB lane may have left a build running or objects half-written; check `ps` before building, and never trust an
   object older than its source.

## 2. Target and frozen files

Target (frozen; official statement in `../problem.md`, benchmark copy `../analysis/official-benchmark-3f3786f/`):

```lean
theorem poincare_4d_topological {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
```

Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`. Forbidden: `sorry`, `admit`, `sorryAx`, new axioms,
`native_decide`, `implemented_by`, `unsafe`, `opaque` tricks, options that weaken checking.

All paths below are relative to
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern` unless they start with `/`
or `../`. Lean 4.35.0. Frozen files (never edit; SHA-256, computed 2026-12-05T14:47Z):

| file | SHA-256 | role |
| --- | --- | --- |
| `Poincare4DModern/Final/MasterReductionV2.lean` | `00f298817838c8eb02a006c083a45c2fb6879679d103cb8c98178a6094d3c4cd` | the ADOPTED top-level reduction (below) |
| `Poincare4DModern/Core/TwoScaleDETInterface4D.lean` | `20ad427b27293a898bc05ec333a6e6634c5a1cbad4661035d106d30c89e51533` | `TwoScaleGenuineSmoothCInfDETStatement` (line 650) |
| `Poincare4DModern/Core/TwoScaleProp16InterfaceV3_4D.lean` | `0dd39250b5d42d2139acbe0b1d05039a7fccac8ea9cd53a0d4b52bebf76e8447` | pillar interface V3: `P1BGeometricHandoffV3` (21), `hP1A_v3` (103), `hP1B_v3` (131) |
| `Poincare4DModern/Outer/BKKPR20_Step3_PreparedSmoothPipelineV2_5D.lean` | `114f8f1d14798b5ff1259442aa039ad752839e9d2a3a4e417523a249ca53bd2d` | consumer of the three outer obligations |
| `Poincare4DModern/Outer/BKKPR20_Step3_PreparedSmoothGeometryResidual5D.lean` | `a4b444f74840f2738ac0bbec7d3d104004e9cb15891a3e649fdf9104eac4d291` | `BKKPR20Step3Obligation5D_preparedSmoothNecks` (50) |
| `Poincare4DModern/Outer/BKKPR20_ActiveEndToEndBridge5D.lean` | `b4fb7e00045a4703c761c50c736ead8a05bc4482e6e68d47004019de332e4498` | old bridge (superseded on the adopted path, still frozen) |
| `Poincare4DModern/Core/TwoScaleProp16Interface4D.lean` | `6d095d9cd33a939e11e4ae883b1181d93912ce4b98c59a5e076e3412c2cc5123` | old pillar interface (superseded by V3, still frozen) |
| `Poincare4DModern/Final/MasterReduction.lean` | `d3df933bac64d736741765b16ab27488594f6736d10cd5112e9478897bd4786a` | old top-level reduction (superseded by V2, still frozen) |
| `vendor/layer_a2/SOURCES.md` | `7ab0347764cdf47ebd117e22ba1d410ba9c674125dd3069d18f014c7f2d50e4f` | hash list of the 1,518 vendored base files |
| `vendor/oai_smooth_sphere/OAI/**` | upstream `github.com/openai/math` 231fff3d, Apache 2.0 | OpenAI's library; never edit |
| `../sources/**` | — | books and papers (git-ignored; read locally only; never commit, upload or quote at length) |

Also frozen by lead decision: every file of the retired lane S2 (`Outer/BKKPR20_Step2_*`, `Accept/S2.lean`).

## 3. Architecture: what the theorem is reduced to

```
poincare_4d_topological
  = Final/MasterReductionV2.lean : poincare_4d_topological_of_active_BKKPR20_pipeline_v2      [GATED, closed]
      (hDET    : TwoScaleGenuineSmoothCInfDETStatement)          -- Layer 2, disc embedding
      (hStep1B : BKKPR20Step1BObligation5D_v2)                   -- Layer 3
      (hStep2  : BKKPR20Step2Obligation5D_v2)                    -- Layer 3   [GATED, closed: Accept/S2.lean]
      (hStep3  : BKKPR20Step3Obligation5D_preparedSmoothNecks)   -- Layer 3
```

- Layer 0/1 (old base: puncture, smoothing of the punctured manifold, capped proper h-cobordism, decomposition and
  shrinking, recognition of the one-point compactification) is vendored verbatim in `vendor/layer_a2`
  (1,518 files, 258,640 lines, compiled objects in `vendor/layer_a2/.lake/build/lib/lean`) and is consumed by the
  master reduction. It is the accepted base of the earlier project.
- Layer 2, the disc embedding statement, is split by the pillar interface V3:
  `Core.twoScaleGenuineSmoothCInfDETStatement_of_v3 : hP1A_v3 → hP1B_v3 → TwoScaleGenuineSmoothCInfDETStatement`
  (`Accept/DET.lean`). Pillar A (`hP1A_v3`): from immersed discs with algebraically dual spheres to a height-two
  capped piece with geometric transverse data (BKKPR chapters 15–16). Pillar B (`hP1B_v3`): from that piece to an
  admissible four-level tower in the sense of OpenAI's library and, through its
  `OAI.DifferentialTopology.Handles.CommonExterior.fill_tower_disk`, to a flat embedded disc.
  Chain of pillar B by exact types: body stages (levels 1–2, lane A9) → kinky layer (level 3, lane A8, gated chart
  plus an open three-level family) → second layer of discs (level 4, lane P1C) → assembly with the prescribed
  boundary germ and the chart into the manifold (lane FAB2) → acceptance (lane P1B).
  Dictionary: `Tower.cappingPattern = [.uncapped, .uncapped, .partiallyCapped, .partiallyCapped]`;
  `Tower.Admissible` needs `SameBoundaryGerm` at each outlet, child interiors disjoint from ALL parent support,
  siblings pairwise disjoint; balanced double points are needed for an untwisted boundary germ.
- Layer 3, the proper h-cobordism (BKKPR chapter 20), is three obligations: Step 1B (handle trading and
  levelling, controlled), Step 2 (closed), Step 3 (Whitney discs / necks on a prepared input).
- Why OpenAI's theorem does not finish the job: `OAI.GeometricTopology.SphereRecognition.homeomorphic_of_homotopy`
  needs a COMPACT globally smooth manifold. The topological case needs the controlled outer layer above; the OpenAI
  library is used as a local tool (tower filling in ℂ², handle-move principles).

## 4. The frontier: the 7 open propositions (machine-checked list)

`Poincare4DModern/Final/Frontier_FR.lean` (SHA-256 `4980d747fcb8c915bf5945b0a2d463e5af6704f0c54a495861b08105097cc740`):

```lean
theorem Poincare4DModern.Final.poincare_4d_topological_of_open_residuals_FR
    (hCasson   : Poincare4DModern.Core.P1ACassonSequentialPendingHyp)
    (hWhitney  : Poincare4DModern.Core.P1AWhitneyCompletionHyp_piece)
    (hTorus    : Poincare4DModern.Core.P1AStage4TorusAttachments_piece)
    (hSep      : Poincare4DModern.Core.P1BHeight2CoreCapSeparationV3)
    (hAssembly : Poincare4DModern.Core.P1BSeparatedGeometricTowerAssemblyV3)
    (hTrade    : Poincare4DModern.Outer.W2PreparedLeveledTrade5D)
    (hStep3    : Poincare4DModern.Outer.Step3SelectedA7RawNeckProducerResidual5D)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
```

Gated by the lead at 2026-12-05T14:46Z: recompiled in a scratch copy, closure walk rooted at the theorem,
120,651 constants, axioms exactly `propext`, `Quot.sound`, `Classical.choice`, no `sorryAx`, no unknown constant,
nothing unsafe or partial. Built by `coord_lead/W2/FR/build_frontier.sh` into the overlay `coord_lead/W2/FR/.direct`.
`coord_lead/W2/FRONTIER.md` is the human-readable copy. The earlier frontier
(`Final/Frontier_A9_V2.lean`, 14:04Z, different residual names) is kept as a record.

| # | proposition | definition (file:line) | lane | state |
| -: | --- | --- | --- | --- |
| 1 | `P1ACassonSequentialPendingHyp` | `Core/BKKPR15_16Stage3SequentialPendingCancellation4D.lean:20` | P1A, helper FAB1 | open. Sequential cancellation of pending Casson/Whitney pairs on the prepared Stage 3 state. FAB1 claimed the "stationary F branch push" piece (`Core/BKKPR15_16Stage3_FAB1_StationaryFBranchPush4D.lean`, not gated). |
| 2 | `P1AWhitneyCompletionHyp_piece` | `Core/BKKPR15_16Stage4PieceV3Handoff4D.lean:126` | P1A, helper A4 | open. Survived A10's attack as typed. A4 has compiled support modules (relative excision), not gated. |
| 3 | `P1AStage4TorusAttachments_piece` | `Core/BKKPR15_16Stage4PieceV3Handoff4D.lean:29` | P1A, helper A3 | open. A3 reports four obstructions on the current proof route (collar clearance, scale budget); P1A's repair of 14:34Z: choose the band start `a'_k` after separating compact skeletons (`Stage4PieceCrossBaseThinning4D`, queued, not gated). |
| 4 | `P1BHeight2CoreCapSeparationV3` | `Core/OAIV3BalancedCapSeparation4D.lean:134` | P1B | open. Cap separation / height raising with balanced double points. |
| 5 | `P1BSeparatedGeometricTowerAssemblyV3` | `Core/OAISeparatedGeometricTowerAssemblyV3_4D.lean:20` | P1B; inside it A9, A8, P1C, FAB2 | open. Needs: body stages as OAI stages (A9, `Accept/A9b.lean` not finished); the selected three-level family (A8: `Accept/A8b.lean` gated, but conditional on A9's body stages and on the chart extension `A8SecondLayerFillChartExtension`, which is the open chartability question of decision 15); an inhabitant of `P1CPreparedRootTorusGeometry` (`Core/OAI_P1C_PreparedRootTori4D.lean:23`) for that family — P1C's gap `P1CSelectedCrossingMeridianFills` (`Core/OAI_P1C_SelectedCrossingFills4D.lean:44`); the assembly (FAB2, `Core/P1BFAB2_TowerAssembly4D.lean`, has an object, not gated). |
| 6 | `W2PreparedLeveledTrade5D` | `Outer/BKKPR20_Step1_W2TradeLeveledStatement5D.lean:20` | S1B | open; NOT attacked by an independent lane. From a same-leveled, cap-free, no-index-0/5 wall-trapped source with controlled ends: a bounded-spread structure `T` with `T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm`, only index 2 and 3, same level, vertical collar. Input non-vacuity is GATED (`Accept/A1.lean a1_leveledTrade_input_nonvacuous`: a source with an index-1 critical point at height 1). **Risk:** the fixed-wall version is false by chamber merging; this version dropped `slabCut` equality but keeps `r_sm` equality, and nobody checked whether the obstruction survives — test the statement on A1's witness before proving it. |
| 7 | `Step3SelectedA7RawNeckProducerResidual5D` | `Outer/BKKPR20_Step3_SelectedA7RawNecks5D.lean:14` | S3, helpers A7, A6, FAB3 | open. A7's part `Step3FingerMoveProducer_A7` (`Outer/BKKPR20_Step3_A7_Interface5D.lean:59`); A6's non-vacuity witness `Accept/A6b.lean` not finished. |

Acceptance files (each: imports, one theorem, `#print axioms`): `Poincare4DModern/Accept/{P1A,P1B,DET,S1B,S2,S3,P1C}.lean`
and helper files `Accept/{A5,A5c,A5d,A5e,A6,A8}.lean`. Their hypothesis lists ARE the residual lists.

**Non-vacuity rule (decisions 8, 9).** Every adopted type that a lane is asked to inhabit needs a compiled witness
(theorem name ending `_nonvacuous`) before the lane is credited CLOSED. Three Step 3 targets in a row turned out to
force an empty index family; this rule exists because of that.

## 5. Statements known to be false or withdrawn — do not walk these roads again

| statement | status | evidence | replaced by |
| --- | --- | --- | --- |
| frozen Step 3 obligation and `BKKPR20Step3Obligation5D_regularNecks` (`Outer/BKKPR20_Step3_ObligationReduction5D.lean:116`) | force an EMPTY excess family | compiled `step3_regular_iff_frozen`, `step3_regular_iff_controlled_geometry_empty` (S3) | — |
| `BKKPR20Step3Obligation5D_preparedNecks` (`Outer/BKKPR20_Step3_PreparedGeometryResidual5D.lean:145`; decision 6) | same defect | compiled `step3_prepared_iff_frozen`, `Step3PreparedNeckWitness5D.isEmpty_excess` | `BKKPR20Step3Obligation5D_preparedSmoothNecks` (decision 8; ADOPTED) |
| `W2OneFourPlanHyp5D`, `W2SameLevelPlanHyp5D` (`Outer/BKKPR20_Step1_W2Reduction5D.lean:184,196`) | FALSE (infinite zig-zag tails trapped by flow-box barriers) | GATED: `Accept/A2.lean a2_refuted : ¬ W2OneFourPlanHyp5D` (unconditional, explicit model). Not gated: `w2OneFourPlanHyp5D_of_zigZag_false_A10`, `w2SameLevelPlanHyp5D_of_zigZag_false_A10` (`Final/Attack_A10_Round2_Step1B.lean`; conditional on the zig-zag source); A1's refutation of the same-level one | `W2WallTrappedSameLevel5D_A1` — PROVED and gated (`Accept/A5e.lean`); trade: see next rows |
| `W2WallTrappedOneFourTrade5D` (`Outer/BKKPR20_Step1_W2TradeStatement5D.lean:41`) — the trade with FIXED walls (`T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut`) | FALSE, unconditionally (merging chamber colours on a radial model) | GATED: `Accept/A1.lean a1_fixedWallTrade_refuted : ¬ W2WallTrappedOneFourTrade5D`. Background: S1B `REPORT.md` section "Fixed-wall truth attack"; A10 `w2WallTrappedOneFourTrade5D_of_mergingChamber_false_A10` | `W2PreparedLeveledTrade5D` (frontier #6) — which STILL demands `T.r_sm = S.r_sm`; only the `slabCut` equality was dropped (see section 4 row 6) |
| `W2ZeroFivePlanHyp5D` | not false — discharged (index 0/5 removal), gated 13:45Z | `Accept/S1B.lean` history | — |
| `P1AWhitneyCompletionHyp_prepared`, `P1AWhitneyCompletionHyp_fineTorus` | FALSE | GATED: `Accept/A4.lean a4_refuted_prepared`, `a4_refuted_fineTorus`. Also compiled `p1aWhitneyCompletionHyp_prepared_false_A10`, `…_fineTorus_false_A10` (`Final/Attack_A10_Round2_P1A.lean`); A4's own refutation modules | `P1AWhitneyCompletionHyp_piece` (frontier #2) |
| `P1AStage4TubingAttachments` (universal over arbitrary outputs), `P1AStage4TorusAttachments_v3` | unprovable as typed (collar clearance not certified; meridional piping scale budget) | compiled `stage4_v3_requires_collar_clearance_A3`, `p1aFineStage3Radius_not_le_stage4PipingBudget_A3` | `P1AStage4TorusAttachments_piece` (frontier #3) |
| `P1ACassonLocalCancellationHyp`, `P1ACassonPreparedActualCancellationHyp` (`Core/BKKPR15_16Stage3ActualLocalCancellation4D.lean:17`) | superseded by P1A (decision 4: residual restricted to what its producer builds) | P1A `REPORT.md` | `P1ACassonSequentialPendingHyp` (frontier #1) |
| pillar interface V1 (`hP1A`/`hP1B`), V2 (`hP1A_v2`/`hP1B_v2`) | V1 mistyped `S_W`; V2 dropped all transverse data, so pillar B would need a tower inside an ARBITRARY height-2 grope neighbourhood, which would give disc embedding for all groups (FQ Lemma 12.1.1, BKKPR Prop. 23.3–23.5) | decision 5 | V3 (ADOPTED) |
| `P1BLocalTowerRealization`, `P1BGeometricTowerAssemblyV3`, `P1BPreparedGeometricTowerAssemblyV3` | superseded splits of pillar B | P1B `REPORT.md` | frontier #4 and #5 |
| `P1CSecondLayerSeparated` (`Core/OAI_P1C_SecondLayer4D.lean:25`) — universal over every three-level family | not provable on the intrinsic model: the model region cannot carry disjoint inessential meridian supports | P1C `REPORT.md`; decision 15 | selected statement `P1CPreparedSecondLayerSeparated` — PROVED and gated (`Accept/P1C.lean`), plus the open producer of row 5 of section 4 |
| "there is a retraction `B k \ A → ∂(B k) \ A`" (pillar A, relative collar excision) | FALSE | A10 note 14:17Z | A4's thin-collar-neighbourhood excision (`Core/BKKPR15_16_A4_RelativeExcision4D.lean`, compiled per A4, not gated) |
| old top-level reduction `Final/MasterReduction.lean` | superseded (names changed on the Layer A side) | A9 `REPORT.md` | `Final/MasterReductionV2.lean` |
| Layer 1 book statements: `ball_to_ball_theorem(_4d)` (`Decomposition/BallToBall.lean:3134,3168`), `starlike_null_theorem_handle` (`Decomposition/RecursivelyStarlike.lean:1716`), `mixedRamifiedBW_shrinks_of_not_summable` (`Decomposition/BingWhitehead.lean:6733`) | weaker than BKKPR Thm 10.1/26.5, 9.18/26.4, 8.1/26.1 as typed (A10 round 1, defects 3–5) | A10 `REPORT.md` | not on the adopted path (the master reduction consumes `vendor/layer_a2`, not these); this is why Layer 1 is quoted 90–100% and not 100% |

General lessons that cost time: (a) a universal statement over arbitrary instances of a structure is usually false
here — carry a "prepared"/"selected" structure built by the producer (decision 4); (b) an obligation asking for a
family may be satisfiable only by the empty family — demand a non-vacuity witness; (c) anonymous `instance`
declarations get auto-generated names that clash across import branches (it blocked the Step 2 composition) — name
every instance (decision 11); (d) a lane's sentence "lane X has stopped" can be wrong — check the process list.

## 6. Claims NOT verified by the lead (reported by lanes; treat as unproved until gated)

The frontier gate does check that everything the frontier theorem USES is free of `sorryAx` and extra axioms. It does
not check modules that are not yet imported by an acceptance file. Not gated, in the lanes' words:

- S1B: `w2_leveledTrade_of_already_pure23`;
  `w2_spread_of_height_scheduled_gap_blocks` (`W2TradeHeightSchedule5D`); the claim that `W2PreparedLeveledTrade5D` is true.
- S3 (14:25Z): seven neck modules (`…SmoothNeckFlatStripAssembly5D`, `…CapInverse5D`, `…ExtendedBand5D`,
  `…ConcreteBlend5D`, `…ConcreteStrips5D`, `…RemovedCaps5D`, `…RetainedCaps5D`) "compiled, standard axioms".
- P1A: `v3_genusOne_root_meridian_nonvacuous`, `FullLocal_NonVacuity`, `ModelNeighborhood`, the transition-band repair
  (`Stage4PieceCrossBaseThinning4D.exists_disjoint_free_thinned_bases`, "queued for build"), the necessity theorem in
  `Stage4PieceCrossBandNecessity4D`.
- P1B: everything beyond the composition `hP1B_v3_of_separatedGeometricTowerAssembly` used by `Accept/P1B.lean`.
- P1C: nothing beyond `Accept/P1C.lean`; the gauge idea of 14:28Z (changing the stage-3 normal trivialization along
  the free `.second` generator) has NO proof.
- A1: nothing beyond `Accept/A1.lean` (gated, section 7).
- A2: the reflected local FOUR move and its work on the upper 4→2 trade geometry (its refutation `Accept/A2.lean` IS gated, section 7).
- A3: `BKKPR15_16_A3_Height2Model4D.lean` "compiled (local non-vacuity ready)"; scale obstruction modules.
- A4: `a4_relativeCollarExcision_of_modelCharts`, `a4_liftCliffordModel` named in the header of `Accept/A4.lean` (the gate printed only the two refutations; the rest of that environment is axiom-clean but its statements were not read).
- A6: continuation modules 1 and 2 of the Step 3 non-vacuity witness; `Accept/A6b.lean` does not exist.
- A7: finger-move producer, "active construction in progress".
- A8: the chartability hypothesis `A8SecondLayerFillChartExtension` of its gated producer is ASSUMED, not proved — the GO/NO-GO of decision 15 is still open.
- A9: body-stage modules 1A and 1B compiled; `Accept/A9b.lean` absent.
- A10: the attack files compile per its report; the lead read the statements but ran no separate gate on them.
- FAB1, FAB2, FAB3: NOTHING gated. `Core/P1BFAB2_TowerAssembly4D.lean` and `Core/P1BFAB2_Probe.lean` have objects;
  `Core/BKKPR15_16Stage3_FAB1_StationaryFBranchPush4D.lean` and `Outer/BKKPR20_Step3_FAB3_AlignedPartnerPushoff.lean`
  exist as sources. The relay that runs these lanes gives the model no thinking budget: gate their output strictly.
- The truth of the 7 frontier propositions themselves. #1–#5 and #7 were read by the attack lane A10 ("survives as
  typed"), which is evidence, not proof; #6 was not attacked at all.

## 7. What IS verified (lead's own gate runs, 2026-12-05; all: three standard axioms, no sorryAx)

| time (UTC) | statement | closure (constants) |
| --- | --- | --- |
| 13:04 | `Final/MasterReductionV2.lean poincare_4d_topological_of_active_BKKPR20_pipeline_v2` against `vendor/layer_a2` — final wiring CLOSED | 89,122 |
| 13:10 | `Accept/A6.lean a6_closed` (`exists_euclidean_neck_blend_4d_A6`, Euclidean neck model) | 97,285 |
| 13:24 | frontier theorem, 9 residuals (`Final/Frontier_A9_V2.lean`, first version) | 118,008 |
| 13:45 | `Accept/S1B.lean` after the zero/five discharge (two old hypotheses) | 102,409 |
| 13:45 | A5's single-slide module (Step 2 reduction) | 102,542 |
| 13:57 | **`Accept/S2.lean step2_closed : BKKPR20Step2Obligation5D_v2`** — Step 2 CLOSED, no hypotheses | 102,718 |
| 13:57 | `Accept/A5c.lean a5c_closed : BKKPR20Step2Obligation5D_v2` — independent second proof | 102,660 |
| 13:57 | S2 + A5c + S1B + S3 in ONE environment (349 modules) | 110,981 |
| 14:04 | frontier theorem, 7 residuals (`Final/Frontier_A9_V2.lean`, sha `af84aacc47cf19db…`) | 120,596 |
| 14:09 | `Accept/A8.lean a8_closed`, `a8_closed_balanced`, `a8_nonvacuous` (kinky-layer chart as an OAI stage) | 81,993 |
| 14:15 | `Accept/A5d.lean a5d_closed : W2SingleCritToExactLevel5D_A5` (+ multi-core swap) | 99,190 |
| 14:21 | `Accept/S1B.lean` on (fixed-wall trade, same-level) and `w2_wallTrappedOneFourTrade_of_moves` | 102,450 |
| 14:26 | `Accept/A5e.lean a5e_closed : W2WallTrappedSameLevel5D_A1` — same-level theorem PROVED | 102,575 |
| 14:39 | `Accept/S1B.lean step1B_closed : W2PreparedLeveledTrade5D → BKKPR20Step1BObligation5D_v2` | 102,578 |
| 14:39 | `Accept/P1C.lean p1c_closed : P1CPreparedSecondLayerSeparated` (+ `p1c_preparedRootTorusGeometry_nonvacuous`) | 80,492 |
| 14:46 | **frontier theorem `Final/Frontier_FR.lean`, 7 residuals (section 4)** | 120,651 |
| 14:51 | `Accept/P1C.lean` in its final form (imports `OAI_P1C_PositiveTowerWitness4D`; `p1c_preparedRootTorusGeometry_positiveBranch_nonvacuous`) | 80,845 |
| 14:54 | `Accept/A2.lean a2_refuted : ¬ W2OneFourPlanHyp5D` (the old universal trade plan is false, unconditionally) | 101,746 |
| 14:55 | `Accept/A1.lean`: `a1_fixedWallTrade_refuted : ¬ W2WallTrappedOneFourTrade5D`; `a1_leveledTrade_input_nonvacuous`; `a1_sameLevel_closed : W2WallTrappedSameLevel5D_A1`; `a1_zigZag_obstruction` | 103,032 |
| 15:10 | `Accept/A4.lean`: `a4_refuted_prepared : ¬ P1AWhitneyCompletionHyp_prepared`, `a4_refuted_fineTorus : ¬ P1AWhitneyCompletionHyp_fineTorus`, `a4_prepared_disjoint_distinct_disc_cores`, `a4_disc_framedWhitney_family` | 99,600 |
| 15:17 | `Accept/A8b.lean`: `a8b_closed : A8ThreeLevelTowerFamilyProducer` (CONDITIONAL producer of the three-level family: assumes A9's body stages and the chart extension `A8SecondLayerFillChartExtension`), `a8b_p1c_to_inwardCharts`, `a8b_prepared_to_inwardCharts`, `a8b_nonvacuous` | 106,680 |

Top-level items: final wiring CLOSED; Step 2 CLOSED; Step 1B open (1 residual); Step 3 open (1 residual);
disc embedding open (5 residuals). **2 of 5.**

## 8. Environment, commands, gates

- Machine: macOS (Darwin 25.6), 16 cores, 128 GB. zsh; there is NO `timeout` command.
- Toolchain: `../toolchains/lean-4.35.0-darwin_aarch64/bin/{lean,lake}`. Mathlib and packages:
  `../stable435/formal/.lake/packages/*` (`lakefile.toml`: `packagesDir = "../stable435/formal/.lake/packages"`).
- Main library objects: `.lake/build/lib/lean/Poincare4DModern/**` (about 3,785 jobs; a rebuild from nothing takes
  hours — do not delete `.lake`).
- **Single-target build** (the only allowed kind while workers run), from `poincare4d_modern`:
  `PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.<Module>`
- NEVER: `lake clean`, `lake update`, a global `lake build`, edits of `lakefile.toml` / `lake-manifest.json`, adding a
  module to the root file `Poincare4DModern.lean`. One build per worker at a time (16 cores shared).
- **Modules that import the OpenAI library** (`Core/OAI*`, `Accept/P1B`, `Accept/DET`, `Accept/P1C`, FAB2, A8, A9b) are
  NOT built by lake: `coord_lead/W2/P1B/build-direct.sh <file.lean>` compiles one file into the overlay
  `Poincare4DModern/Accept/.direct` (symlink mirror of the main library plus direct-built objects; OAI objects in
  `vendor/oai_smooth_sphere/.lake/build/lib/lean`). Build dependencies first, in import order.
- **Frontier / master reduction** need `vendor/layer_a2` as well: `coord_lead/W2/FR/build_frontier.sh`
  (overlay `coord_lead/W2/FR/.direct`). The script refreshes its symlinks at each run.
- **Gates (read-only lead tools, `coord_lead/tools/`)**:
  - `gate.sh "<Module> [<Module> …]" "<theorem> …"` — loads compiled main-library modules as one environment, walks
    every project constant for `sorryAx` and non-standard axioms, prints the named types.
  - `gate_oai.sh` — same, with the OAI overlay path first (for OAI-dependent modules).
  - `gate_file.sh <file> <theorem> <overlay>` — for one file compiled outside the main library: recompiles a scratch
    copy and walks the closure ROOTED AT THE THEOREM (axioms, `sorryAx`, unknown constants, unsafe/partial).
  - `gate.sh`/`gate_oai.sh` take their walker from
    `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/tools/modern_audit/AuditRoot.lean`
    (branch `agent/claude`, commit `7103118e61`). All three write scratch files to a session directory under
    `/private/tmp/claude-502/…/scratchpad/gates`; if it is gone, `mkdir -p` it or set `GATE_SCRATCH` (gate_file.sh) /
    edit the variable `G` (the other two).
- Known traps: (1) a scratch library directory placed FIRST in `LEAN_PATH` shadows the whole `Poincare4DModern` root;
  (2) the module walker of `gate.sh` does not root a theorem declared in the gate file itself — use `gate_file.sh`;
  (3) `collectAxioms`-style checks skip unknown constants — the walkers report `unknown=` explicitly, it must be 0;
  (4) a gate must also reject unsafe/partial/`implemented_by` definitions (the walker prints them);
  (5) `#print axioms` at the end of a worker's file is the worker's evidence, not the gate;
  (6) compare the TYPE printed by the gate with the adopted statement character by character — a lane may have
  changed a definition under the same name (frozen hashes of section 2 protect the top of the chain only);
  (7) object freshness: an `.olean` older than its source means the gate is reading an old proof.
- Git: the main checkout (`..`, branch `main`) has `poincare4d_modern/` UNTRACKED; the working tree is the truth.
  Snapshots are made with a temporary index onto the local branch `claude/modern-takeover` (objects, `.direct`,
  `.accept`, PDFs excluded). Coordination records: branch `integration` at `/Users/zeng/Lean4D-worktrees/integration`,
  `coord/resumptions/20261205-modern-takeover/TAKEOVER.md` (sections 1–8). Lead worktree:
  `/Users/zeng/Lean4D-worktrees/claude` (branch `agent/claude`). No push without the user's word; never force; never
  touch remote `main`; never rewrite local branches.

## 9. The workers: who they are and how to restart each kind

Working files of the wave: `coord_lead/RULES.md` (common rules every worker reads first),
`coord_lead/W2/<LANE>/{PROMPT.md, CONTINUE<n>.md, REPORT.md, HANDOVER.md, events-*.jsonl, run-*.txt, build logs}`,
`coord_lead/W2/INTERFACE_NOTES.md` (append-only shared notes; entries starting `## LEAD` are binding decisions),
`coord_lead/W2/runs.jsonl`, `coord_lead/W2/supervisor.log`.

- **Codex CLI** (lanes S1B, S2 [retired], S3, P1A, P1B, P1C, one-shot FR): `codex exec --yolo -m gpt-6.2-sol`,
  reasoning effort "ultra". New lane: write `coord_lead/W2/<LANE>/PROMPT.md`, then
  `coord_lead/tools/launch.sh codex <LANE> PROMPT.md`. Resume the SAME thread:
  `coord_lead/tools/launch.sh codex <LANE> CONTINUE<n>.md <thread id>` (thread ids in each `HANDOVER.md`; the prompt
  file is piped at launch, so write it first). `coord_lead/tools/supervise.sh` auto-resumes the lanes in its list
  (`S1B S3 P1A P1B P1C`) every 60 s with a generic continuation unless the lane reports CLOSED, asks a
  "QUESTION FOR LEAD" without a lead-written next CONTINUE file, has a file `HOLD`, or used 10 continuations.
  **It is stopped now by the file `coord_lead/W2/STOP_SUPERVISOR`; rename that file before starting it again**
  (`nohup zsh coord_lead/tools/supervise.sh > /dev/null 2>&1 &`). Never edit the script while it runs. Codex sessions
  ran from 15 minutes to more than 3 hours each.
- **Antigravity CLI `agy`** (helper lanes A1–A10): `agy --dangerously-skip-permissions --model gemini-4-neon-xhigh`
  (plain model, not the orchestrator agent). `coord_lead/tools/launch_agy.sh <LANE> <prompt file> [<conversation id>]`.
  Start ONE AT A TIME, at least 20–30 s apart (simultaneous starts fail with "Eligibility check failed"). Runs die now
  and then with "network issue … EOF" (exit 3): resume the same conversation with a short CONTINUE file. **Service
  credits ran out at about 14:14Z on 2026-12-05 ("AI credits balance is too low … 429"); the user expects them back
  about 2026-12-07.** Do not relaunch before that. Each helper writes only files containing `_A<n>_`,
  `Accept/A<n>*.lean` and its own directory. A5 was the fastest closer of the wave.
- **FAB1–FAB3** (Claude Code CLI, "Fable 5.2 xhigh", through the user's third-party API relay): started and operated
  by the user's OTHER session (tmux socket `p4dfab`, sessions `fab1`, `fab2`, `fab3`), not by the lead. Briefs
  `coord_lead/W2/FAB{1,2,3}/PROMPT.md`, long-term goals `coord_lead/W2/FAB{1,2,3}/GOALS.md` (set with `/goal`); they
  keep their own `HANDOVER.md`. Evaluation by that session after 40 minutes: the relay sent 338 requests with zero
  thinking tokens and no prompt cache, message ids are generated by the relay, so the model behind it is unverified;
  the user says the relay is not metered ("无限量"). FAB2 produced a compiled file, FAB1 and FAB3 had produced no Lean
  file at that time. **THEY WERE NOT PAUSED — read section 1a.** Rule that was in force for helpers of the Claude
  family: they run on the user's API key, never on the machine's existing login, and not as sub-agents of the lead.
- **DeepSeek CLI** (`deepseek exec --auto`, lane F1): ran 64 minutes and produced only closure tables. Not worth using
  for more than mechanical trivia.
- Other processes on this machine (`agy … gemini-pro-orchestrator`, `claude` processes under
  `/Users/zeng/.gemini/antigravity/scratch/project*`, codex app-server) belong to the user's other work: never touch.
- Mode of work fixed by the user: the lead writes NO Lean; it sets direction, freezes acceptance statements, launches
  CLI workers, gates by machine, keeps records. Progress is always reported in percentages on the ruler of
  section 10, headline = the lower verifiable number. Reports to the user are in Chinese.

## 10. Ruler and history (one ruler across time)

Weights (from the audit of 2026-12-02, never changed): Layer 0 old base 13, Layer 1 decomposition/shrinking 12,
Layer 2 disc embedding 45, Layer 3 proper h-cobordism 29, final wiring 1.

| time | L0 | L1 | L2 | L3 | final | total | what changed |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2026-12-05 start of the takeover | 100 | 90–100 | 25–35 | 50–60 | 0 | about 50% | state inherited from the Antigravity tree |
| 2026-12-05 13:15Z | 100 | 90–100 | 25–35 | 50–60 | 100 | about 51% | final wiring gated |
| 2026-12-05 14:00Z | 100 | 90–100 | 25–35 | 62–70 | 100 | about 54% (54–62%) | Step 2 closed and gated |
| 2026-12-05 pause | 100 | 90–100 | 25–35 | 62–70 | 100 | **about 54% (54–62%)** | Step 1B down to one residual, same-level theorem proved; not credited because the residual stands |

Which numbers are counts and which are estimates. COUNTS: top-level items closed (2 of 5); residual propositions
(7); gate results of section 7; files and objects. ESTIMATES: every layer percentage except 0 and 100 — they are the
lead's judgement of the share of the layer's mathematics that is formalized, anchored on the counts; L1 is quoted
90–100 because of the three weakened book statements of section 5. The remaining 7 propositions are NOT of equal
size: #1–#5 (disc embedding) carry most of the remaining weight (45 × about 0.7), and the geometric tower assembly
(#5) and the Casson cancellation (#1) are the deepest. No dated completion estimate is given: the rate of the last
day (two top-level items closed in about 3.5 hours of a 15-lane fleet) does not transfer to the remaining five
propositions, which are the hard core of chapters 15–17 and 20.

## 11. Decisions of the lead, one line each (full text: `coord_lead/W2/INTERFACE_NOTES.md`, entries `## LEAD`)

1. Pillar interface V2 adopted (later replaced, see 5).
2. Outer obligations may get `_v2` forms under new names: upstream may only strengthen its output, downstream may only add hypotheses the upstream provides; nobody edits the frozen bridge.
3. A REDUCED report is a checkpoint, lanes are resumed until CLOSED; the first compiled statement with the announced type wins.
4. A residual inside a lane that is false or unprovable is replaced at once by the lane (restrict to what the producer builds, strengthen its certificate); cross-lane statements stay as adopted.
5. Pillar interface V3 (with genuine geometric transverse data) replaces V2.
6. Step 3 target `preparedNecks` (retired by 8).
7. Helper lanes A1–A10 take named pieces; parents do not duplicate a piece while its helper runs.
8. Step 3 target = `BKKPR20Step3Obligation5D_preparedSmoothNecks`; non-vacuity witnesses for every adopted type.
9. Final wiring gated; A10's Layer 1 defects are off the adopted path; DET accepts only nullhomotopic duals; non-vacuity is built in parallel and is mandatory before credit.
10. Helper lanes FAB1–FAB3; CLAIM protocol in the notes; nobody stops or restarts another lane.
11. No anonymous instances (name clash across import branches).
12. Step 2 CLOSED; lane S2 retired, files frozen; pillar B split into items (P1B, P1C, A9, A8, FAB2).
13. Step 1B allocation (S1B trade and consumer; A2, A1, A5 pieces).
14. / 14a. The same-level theorem under ONE name `W2WallTrappedSameLevel5D_A1` (proved by A5); the trade statement declared under attack.
15. Pillar B second layer: route (a) a SELECTED family containing the pre-contraction transverse capped tori; fallback (b) separate on the manifold side, then chart.
16. Antigravity lanes pause when their runs end (credits); handover files; pieces of a stopped helper pass to its parent lane.
17. `Accept/P1C` retargeted to the selected consumer; pre-contraction torus retention approved additively (new names; V3 replaced only after a gated composition and non-vacuity witness); frontier rebuilds move to the Codex task FR; S1B owes the input non-vacuity of the new trade residual.
18. The project pauses when the running sessions end; nothing is resumed; every lane leaves compiled files or an explicit "in progress, not compiled" list.
18a. FAB1–FAB3 are exempt from the pause by the user's instruction: they run on, unsupervised and ungated (section 1a).

## 12. Restart: what to do first, in order

1. Read this file, then `coord_lead/RULES.md`, then the `## LEAD` entries of `coord_lead/W2/INTERFACE_NOTES.md` from
   decision 12 on, then `coord_lead/W2/FRONTIER.md`. Do the checks of section 1a (the FAB lanes) BEFORE anything else
   that reads the tree.
2. Confirm nothing else runs: `ps -axo pid,etime,command | grep -E '[c]odex exec|[a]gy --dangerously'` (ignore the
   orchestrator processes of the user's other work). Confirm `coord_lead/W2/STOP_SUPERVISOR` exists.
3. Check the frozen hashes of section 2 (`shasum -a 256 <file>`).
4. Re-run the frontier gate; it must reproduce section 4:
   `coord_lead/tools/gate_file.sh Poincare4DModern/Final/Frontier_FR.lean Poincare4DModern.Final.poincare_4d_topological_of_open_residuals_FR coord_lead/W2/FR/.direct`
   If an acceptance file changed after this checkpoint, rebuild the frontier first (relaunch FR, section 9) and gate
   the new one.
5. Read each lane's `HANDOVER.md` (lead's tool: thread/conversation id, runs, files without a fresh object, gated
   items, next step) and `REPORT.md` (the lane's own account). Regenerate the handovers if anything ran since:
   `python3 coord_lead/tools/lane_handover.py --table; python3 coord_lead/tools/agy_handover.py`.
6. Gate what section 13 lists as "arrived but not gated", one file at a time. Credit nothing else.
7. Decide the workforce (the user decides the tools): Codex lanes can resume at once in their threads; agy lanes
   after the credits return (about 2026-12-07); FAB lanes through the user's relay session.
8. Order of attack suggested by the lead: (i) frontier #6 `W2PreparedLeveledTrade5D` — first an independent attack on
   the statement and its input non-vacuity, then the proof; with #7 it closes Layer 3 (29 weight points, 62–70% now);
   (ii) #7 Step 3 with A7's finger-move producer and A6's witness; (iii) pillar A #2, #3 (helpers were closest),
   then #1; (iv) pillar B: #4, and for #5 first the GO/NO-GO on a common chart for the selected family (decision 15),
   because it decides between routes (a) and (b).
9. Keep the rules that made the gated results trustworthy: statements frozen before proofs; an independent attack
   lane on every newly adopted statement; non-vacuity witnesses; the lead's own gate before any credit; percentages on
   the one ruler, lower number as headline.

## 13. Final state of the lanes (FINAL — written 2026-12-05T15:46Z, after the last supervised session ended)

**All supervised workers have stopped.** The last one (A9) ended at 15:42:45Z. At 15:43Z the process list showed no
`codex exec` and no `agy --dangerously-skip-permissions` worker of this project, and no `lean`/`lake` build. The
supervisor is stopped (`coord_lead/W2/STOP_SUPERVISOR` is in place). Nothing was force-stopped. The only workers
still running are FAB1–FAB3 (section 1a), by the user's instruction.

**The lead's last gate (this is the reference point for everything in this file):** 2026-12-05T15:43:42Z–15:44:03Z,
after rebuilding the frontier against the final objects (`coord_lead/W2/FR/build_frontier.sh`):
`Final/Frontier_FR.lean` SHA-256 `4980d747fcb8c915…`, closure 120,651 constants, axioms `propext`, `Quot.sound`,
`Classical.choice`, `sorryAx` not reached, 0 unknown, 0 unsafe/partial; hypotheses = the 7 propositions of section 4.
All frozen hashes of section 2 were intact at that time.

**Progress at the pause, same ruler: about 54% (54–62%). Top-level items closed: 2 of 5. The theorem is OPEN.**
What the last hour added without moving the number: Step 1B stands on one residual whose input is inhabited (gated)
and whose predecessor statements are refuted by compiled theorems; the same-level theorem has two independent proofs;
pillar B has a gated selected consumer (P1C) and a gated conditional three-level producer (A8b).

Lanes (handover files regenerated at 15:44Z; "files without fresh object" counts wave-2 files of the lane that have no
compiled object newer than their source — they are listed by name in each `HANDOVER.md`):

| lane | tool / model | thread or conversation id | run | last status line (lane's words) | files without fresh object |
| --- | --- | --- | --- | --- | --- |
| S1B | Codex CLI gpt-6.2-sol ultra | `01a245e7-45e9-7ed3-8673-eb2a8313209b` | ended | STATUS: REDUCED (1 residual: W2PreparedLeveledTrade5D) | 0 |
| S2 | Codex CLI gpt-6.2-sol ultra | `01a245e7-5596-7523-a424-f7f225d926d3` | ended | # W2-S2 — Step 2: CLOSED (adopted V2) | 7 |
| S3 | Codex CLI gpt-6.2-sol ultra | `01a245e7-6546-7293-b186-ee556a8c48d8` | ended | STATUS: REDUCED (1 residual: Step3SelectedA7RawNeckProducerResidual5D) | 1 |
| P1A | Codex CLI gpt-6.2-sol ultra | `01a245e7-74f6-7702-a36b-7be8ae1c19b4` | ended | STATUS: REDUCED (3 residuals: P1ACassonSequentialPendingHyp, P1AWhitneyCompletionHyp_piece, P1AStage4TorusAtta | 9 |
| P1B | Codex CLI gpt-6.2-sol ultra | `01a245e7-84a9-7e92-8db0-6c9e97c908ab` | ended | STATUS: REDUCED (2 residuals: P1BHeight2CoreCapSeparationV3, P1BSeparatedGeometricTowerAssemblyV3) | 1 |
| P1C | Codex CLI gpt-6.2-sol ultra | `01a2467f-97d3-7c52-ae09-c7329797f6f6` | ended | STATUS: REDUCED (1 residual: P1CSelectedCrossingMeridianFills) | 0 |
| FR | Codex CLI gpt-6.2-sol ultra | `01a246a6-8a19-7af3-a11d-069d21e34c7d` | ended | STATUS: CLOSED (frontier of 2026-12-05T14:42:02Z, 7 residuals) | 0 |
| A1 | agy gemini-4-neon-xhigh | `483f9fac-b1b0-45a7-a792-e7501b4cd38f` | ended | STATUS: CLOSED (Decision 14a/17: ¬ W2WallTrappedOneFourTrade5D compiled, W2PreparedLeveledTrade5D input non-va | 1 |
| A2 | agy gemini-4-neon-xhigh | `9315c52e-61f8-4429-9e10-b6cbe4874f21` | ended | STATUS: REFUTED (W2OneFourPlanHyp5D unconditionally refuted in Accept/A2.lean; paused per Decision 18) | 0 |
| A3 | agy gemini-4-neon-xhigh | `23be8bf1-6a73-471f-9139-2adfe9a7f339` | ended | STATUS: PAUSED (Decision 18; target P1AStage4TorusAttachments_piece open with 4 audited gaps; 5 _A3_ core modu | 0 |
| A4 | agy gemini-4-neon-xhigh | `e41e3c50-b8f2-4602-a33f-3f8028fd4bfc` | ended | STATUS: REDUCED (1 residual: P1AWhitneyCompletionHyp_piece; former targets P1AWhitneyCompletionHyp_prepared an | 0 |
| A5 | agy gemini-4-neon-xhigh | `54193926-c68a-4f53-956b-a0a21a37a8de` | ended | STATUS: CLOSED | 0 |
| A6 | agy gemini-4-neon-xhigh | `88385b1d-0acb-4c87-88ff-d5060b897f1b` | ended | STATUS: PAUSED (Part 1 CLOSED & gated; Continuation 1/2 Modules 1, 2, 3a compiled cleanly — 1 remaining module | 0 |
| A7 | agy gemini-4-neon-xhigh | `b3ddedb7-aeb2-49f8-bc7c-02bff48d4bff` | ended | STATUS: REDUCED (1 residual: Step3FingerMoveProducer_A7 — PAUSED per Decision 18; 10 of 12 _A7_ modules compil | 0 |
| A8 | agy gemini-4-neon-xhigh | `a8b808d2-4c0c-47aa-b93e-e66e0697d582` | ended | STATUS: CLOSED | 0 |
| A9 | agy gemini-4-neon-xhigh | `e7eb25fb-91ad-42b1-aa02-9e58d01ae2d8` | ended | STATUS: PAUSED (MasterReductionV2 & Frontier_A9_V2 CLOSED & GATED; Part (b) Pillar B item 5 Modules 1A, 1B, 2A | 0 |
| A10 | agy gemini-4-neon-xhigh | `3867f2b2-6dd3-4a6f-842a-359b2c73224a` | ended | STATUS: ATTACK ROUND 2 DONE (5 defects) | 0 |

Handover files: `coord_lead/W2/<LANE>/HANDOVER.md` for S1B, S2, S3, P1A, P1B, P1C, FR (tool `lane_handover.py`, with a
full file list `FILES.tsv`) and A1–A10 (tool `agy_handover.py`); `coord_lead/W2/FAB<n>/HANDOVER.md` are written by the
FAB lanes themselves (FAB2 and FAB3 had one at 15:44Z, FAB1 had none) and are NOT checked by the lead.
Lead-written briefs that were never launched: `coord_lead/W2/P1C/CONTINUE1.md` (the answer to P1C's question; resume
P1C with it).

Arrived but NOT gated at the pause (gate before use):
- every module listed in section 6;
- A9's body-stage modules `Core/OAI_A9_{SeamAndTorusBridge,SeamGluing,IntrinsicStage,IntrinsicStageGlue}4D.lean`
  (compiled per A9; `Accept/A9b.lean` was never written);
- A3's five `_A3_` modules (no acceptance file); A6's continuation modules (no `Accept/A6b.lean`); A7's ten modules;
- P1C's `Core/OAI_P1C_ParallelTorusGeneratorTransport4D.lean` (no object in the paths the lead reads);
- all FAB files, including what the FAB lanes posted at 15:05Z–15:35Z (FAB2 "G1 proved", FAB3 "the `L_g_cancel` clause
  … is an empty sum" — if true, the latter is a statement-level finding about a Step 3 structure and must be examined
  before anybody proves frontier #7).

SHA-256 of the acceptance files and of the files a FAB lane must not touch, at the last gate (compare first, section 1a):

| file | SHA-256 |
| --- | --- |
| `Poincare4DModern/Accept/A1.lean` | `8fd4d66193a46a5b00ee59bd17dc166e94ab743d00794a0d05e8a96168eb3044` |
| `Poincare4DModern/Accept/A2.lean` | `ff76e822010371bbbaf782580e197ea00fd9bc4cbc87a1fc75f4554140f8afa7` |
| `Poincare4DModern/Accept/A4.lean` | `541dd0b24bb26aa2f9a4728a2ec52495c85d85f9fa2339a2c7bfd2296457d04f` |
| `Poincare4DModern/Accept/A5.lean` | `913eb68e4fb80e6d50f4771ee77f60519faf67bc99f775dab00bfff23d3beb83` |
| `Poincare4DModern/Accept/A5c.lean` | `e91c06924cda1b1d512f5b5554f4341599ffe373f1ede1997ba51c31d715c4b7` |
| `Poincare4DModern/Accept/A5d.lean` | `fc21aa34de8a5a7bfc4138127c6861ed9349c542cb7d42c0d518cbf76ab939ae` |
| `Poincare4DModern/Accept/A5e.lean` | `53c3d797e5ae37758945fbc1daafce172acba6cb4405631b7205bdcc8c6bfa3f` |
| `Poincare4DModern/Accept/A6.lean` | `e560e370d88eb926077437c1703a6d2f75b6f73b5e385e5d372e6d5f635a3ef8` |
| `Poincare4DModern/Accept/A8.lean` | `139c480a4b431e3bfe794a4c47250556c346448db043414bd5c5544bb33688dc` |
| `Poincare4DModern/Accept/A8b.lean` | `50ca31d7f14d27197cca6814c547f6a3b9a4a53b386d85fcefd7bbd1b3e5e42c` |
| `Poincare4DModern/Accept/DET.lean` | `409366a5a6f3f6215f53629d339de0581cab85977615369831770c23b6f232ff` |
| `Poincare4DModern/Accept/P1A.lean` | `19907fa96ab503f66cf1eee3cabf8de188069ecaaebe1fc8445a1c942373695a` |
| `Poincare4DModern/Accept/P1B.lean` | `b1a880e99db3d1e8b27a29baba200b0bfe287f0b709cee38dc02d6a62b37ed1d` |
| `Poincare4DModern/Accept/P1C.lean` | `97c5a0d0e813512d2265f89ecb70533091829c76fdb6214a184ad8f6548dd496` |
| `Poincare4DModern/Accept/S1B.lean` | `506620dee1f79d4e694974288181b861caec0baec86d01eab7450f5009c612a3` |
| `Poincare4DModern/Accept/S2.lean` | `29ee234c7a46bd50c786e11cde5d3c4b3744ecece37c5de456e65ccc8eea5f4f` |
| `Poincare4DModern/Accept/S3.lean` | `c30a1a60d57e92b4ca1b36faff0c472ffcccfa774464b7f93e01ef873c125e17` |
| `Poincare4DModern/Final/Frontier_FR.lean` | `4980d747fcb8c915bf5945b0a2d463e5af6704f0c54a495861b08105097cc740` |
| `coord_lead/W2/FRONTIER.md` | `f6a49bf5ebf41f57fea5f05678b9dcb4f4551e6ea013c873521fb0a56736ddaa` |
| `lakefile.toml` | `fd3e0713f32f72b011f8eaf3226eb948e91127330cc3c3a976c5769bfae8278a` |

**Git.** Snapshot branch (local, in the main checkout `..`, never pushed): `claude/modern-takeover`.
Content snapshot of the tree at the pause: commit `90b860904f864db01ab40399f5587249638a4ce1` (parent `e44f2eb620`, 14:42Z; before it `4f42d303a5`
14:00Z, `51119821f6` 13:12Z, `c787acc9ad`). The commit that contains this very sentence is its child on the same
branch (same tree plus this file's last edit). Objects (`.lake`, `.direct`, `.accept`) and PDFs are not in the
snapshots; the compiled objects exist only in the working tree. The working tree keeps changing after the snapshot
because the FAB lanes run on (section 1a). Record on the coordination branch: `integration`,
`coord/resumptions/20261205-modern-takeover/TAKEOVER.md` section 8 and the pointer
`coord/resumptions/20261205-modern-takeover/CHECKPOINT_POINTER.md`.
