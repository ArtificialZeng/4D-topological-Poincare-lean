# HANDOFF — LEAD-R17-AUDIT (Sessions 1 & 2)

Scope: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_r17_residual_audit` (`Poincare4D.RAU`).
Audit status: **DONE** — all six audited ledger rows (`5, 6, 7, 4, 12, 13`) have complete T1 inventories, T2 consumer lists, T3 verdict tables, compiled connection terms, and exact gap statements in `RESIDUALS.md`, `COUNTS.md`, `TRUTH.md`, and `source/RAURow{5,6,7,4,12,13}.lean`.
Joint six-module gate self-audit: `dev/probe/runs/036-RAUJointAudit/log.txt` (exit 0, `TOTAL_RAU_DECLS=47`, `BAD_COUNT=0`, std3 axioms only, zero unsafe/partial/`_unsafe_rec`, all 6 latest official receipts exit 0 with matching `source_sha256`, every module ≤ 146 lines).

---

## 1. GATE ROOTS (`PROVED` — official builds exit 0)

Every module in `source/` compiles cleanly under `environment/environment.json` and imports jointly with all other `RAU*` modules.

### Unconditional / actual-object connection theorems (`PROVED`)

| Fully qualified name | Module | Official receipt | What it connects / witnesses |
|---|---|---|---|
| `Poincare4D.RAU.r5_canonicalGeometricTower` | `RAURow5` | `build/RAURow5-001.json` (exit 0, 0 warnings) | Assembles `PlacementContractR3.GeometricTower T m` from `correctedCalibration`, `finiteSpines`, and `certifiedSmoothStage` (`smoothStageTarget_holds_nov18`). |
| `Poincare4D.RAU.r5_geometricTower_connected` | `RAURow5` | `build/RAURow5-001.json` | `Nonempty (GeometricTower T m)` for every nonterminal-through-`m` `LevelTree`. |
| `Poincare4D.RAU.r5_geometricTower_unary_nonvacuous` | `RAURow5` | `build/RAURow5-001.json` | Unconditional non-vacuity witness on `JointAssociation.unary`. |
| `Poincare4D.RAU.r5_sbDefiningData_connected` | `RAURow5` | `build/RAURow5-001.json` | `ActualSBDefining.actualSBDefiningData` connects to `Nonempty (SBDefiningData T)` for every `NoTerminalVertices T`. |
| `Poincare4D.RAU.r5_sbDefiningData_unary_nonvacuous` | `RAURow5` | `build/RAURow5-001.json` | Unconditional non-vacuity witness on `JointAssociation.unary`. |
| `Poincare4D.RAU.r5_modelClosedFrame_unary_nonvacuous` | `RAURow5` | `build/RAURow5-001.json` | Model-only inhabitant of `R10F.Corrected.FramedTower (Stage unary 5) unary` + `ClosedFrame`. |
| `Poincare4D.RAU.r6_generic_immersion_of_selfTransverse_and_tripleExclusion` | `RAURow6` | `build/RAURow6-002.json` (exit 0; 2 deprecation warnings `if_pos`/`if_neg`) | Composes `finiteSelfTransversalityTarget_holds` and `finiteTripleExclusionTarget_holds` with explicit homotopy concatenation of `RelativeReplacement` on any smooth 4-manifold `X` with `JFour` boundary. |
| `Poincare4D.RAU.r7_winding_gauge_connected` | `RAURow7` | `build/RAURow7-001.json` (exit 0, 0 warnings) | Connects `CircleDegreeWinding` / `FreeNormalLoopClassification` into `R11F.relativeGaugeExtension_iff_winding`. |
| `Poincare4D.RAU.r7_actual_continuous_normal_frames_connected` | `RAURow7` | `build/RAURow7-001.json` | Connects `OriginalSmoothSphereTubes.exists_original_realization_with_continuous_normal_frames` on any homotopy 4-sphere `M ≃ₕ Sphere4` and puncture `p : M`. |
| `Poincare4D.RAU.r4_original_to_anchored_connected` | `RAURow4` | `build/RAURow4-001.json` (exit 0, 0 warnings) | Connects `exists_original_countable_morse_decomposition` directly to `anchoredOriginalRealization seed` with `stagesMeetFrontier` on the same `W U`. |
| `Poincare4D.RAU.r4_colimit_realization_connected` | `RAURow4` | `build/RAURow4-001.json` | Connects `actualCountableHomeomorph` to `R.realization` on every `OriginalRealization U`. |
| `Poincare4D.RAU.r12_smooth_onePair_cancellation_compiled` | `RAURow12` | `build/RAURow12-001.json` (exit 0, 0 warnings) | Verifies `ActualRelativeCancellationAssemblyProof.relativeCancellationAssemblyTarget_holds` compiles in the master environment (while documenting it is orphaned from `H345MasterR4`). |

### Compiled gap definitions (`def … : Prop`, zero axioms, zero `sorry`)

- **`RAURow5`** (`build/RAURow5-001.json`): `R5Gap_RawStageComparison`, `R5Gap_CorrectedRequestRead`, `R5Gap_PostPassTowers`, `R5Gap_ActualMiddleBConstructed`, `R5Gap_MarkedStageChoice`, `R5Gap_CassonExtensionLeaf`, `R5Gap_ActualRetainedGeometryR3`.
- **`RAURow6`** (`build/RAURow6-002.json`): `R6Gap_H3OrientedSheetsOnBSystem`, `R6Gap_H3AugmentedOrientation`, `R6Gap_H3CleanPostPassAttachments`, `R6Gap_H1I5MasterWiring` (plus external `Poincare4D.GPL.Global.globalDiskTransversalityTarget` in `lead_row4_general_position`).
- **`RAURow7`** (`build/RAURow7-001.json`): `R7Gap_H4BoundaryPhaseReads`, `R7Gap_H4FramingOnSelectedPackage`, `R7Gap_AnchoredSphereTubes`.
- **`RAURow4`** (`build/RAURow4-001.json`): `R4Gap_OwnH1LeavesR22`, `R4Gap_OwnH2LeavesR2`, `R4Gap_ExportChecks`.
- **`RAURow12`** (`build/RAURow12-001.json`): `R12Gap_OneChunkExchange`, `R12Gap_H2HandleCancellationAndSlides`.
- **`RAURow13`** (`build/RAURow13-001.json`): `R13Gap_OwnH67LeavesR4`, `R13Gap_PerCertificateH67Geometry`, `R13Gap_OwnRealizationBlockCharts`, `R13Gap_OwnRealizationProduct`.

---

## 2. Non-vacuity labels and producers

| Theorem | Label | Producer / inhabitant |
|---|---|---|
| `r5_canonicalGeometricTower`, `r5_geometricTower_connected`, `r5_geometricTower_unary_nonvacuous` | **UNCONDITIONAL (model tree)** | Inhabited unconditionally on `JointAssociation.unary` (`Nat.zero_lt_one`); `PlacementContractR3.correctedCalibration`, `SpinesR3Assembly.finiteSpines`, `ActualSBDefining.certifiedSmoothStage`. |
| `r5_sbDefiningData_connected`, `r5_sbDefiningData_unary_nonvacuous` | **UNCONDITIONAL (model tree)** | Inhabited unconditionally on `JointAssociation.unary` via `ActualSBDefining.actualSBDefiningData`. |
| `r5_modelClosedFrame_unary_nonvacuous` | **MODEL-ONLY (NOT ACTUAL `W U`)** | `R10F.Corrected.Model.unary_wide_closedFrame` on abstract `Stage unary 5`. |
| `r6_generic_immersion_of_selfTransverse_and_tripleExclusion` | **CONDITIONAL (arbitrary smooth 4-manifold `X` with `JFour`)** | Applies to any actual smooth 4-piece (`FullLevel` / `SmoothFourPiece`) once `JFour` manifold structure + smooth interior immersion `d : ℂ → X` + `InjOn d (S \ U)` are supplied; no actual-H3 producer yet supplies those inputs into `H3.OrientedSheets`. |
| `r7_winding_gauge_connected` | **UNCONDITIONAL (abstract gauge circle)** | Inhabited for any `r > 0` and continuous maps `GaugeCircle r → Circle`; consumed directly by `R11FWindingGauge`. |
| `r7_actual_continuous_normal_frames_connected` | **ACTUAL OBJECT (`W U`, existential in `U, R`)** | `OriginalSmoothSphereTubes.exists_original_realization_with_continuous_normal_frames` on any `(M ≃ₕ Sphere4, p : M)` (e.g. `Sphere4` itself via `HomotopyEquiv.refl`). |
| `r4_original_to_anchored_connected` | **ACTUAL OBJECT (`W U`)** | `OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition` + `H1.Handle.H1F.anchoredOriginalRealization_stagesMeetFrontier` on any `(M ≃ₕ Sphere4, p : M)`. |
| `r4_colimit_realization_connected` | **ACTUAL OBJECT (`W U`)** | Every `R : OriginalRealization U` produced by `exists_original_countable_morse_decomposition`. |
| `r12_smooth_onePair_cancellation_compiled` | **CONDITIONAL (actual `W U`, ORPHAN)** | `ActualRelativeCancellationAssemblyProof.relativeCancellationAssemblyTarget_holds`; requires supplied smooth 2/3-pair data `ψ, Ψ, hsingle2, hsingle3` on `OriginalRealization U` and has no consumer in `H345MasterR4`. |

---

## 3. `REDUCED` results (conditional connections — every remaining hypothesis named)

These compiled `RAU*` theorems verify exact frame reductions; their conclusions remain conditional on the listed open hypotheses:

1. **`Poincare4D.RAU.r7_fittedProducts_of_framing_and_atlas`** (`RAURow7`, `build/RAURow7-001.json`): reduces `H345.R4.FittedProducts M` to `M : H4BoundaryPhaseReads H`, `hF : H4WhitneyFramingLeaf M`, and `hA : CalibratedAtlasLeaf M` (all three OPEN; captured by `R7Gap_H4BoundaryPhaseReads` and `R7Gap_H4FramingOnSelectedPackage`).
2. **`Poincare4D.RAU.r4_h1_anchored_reduction_connected`** (`RAURow4`, `build/RAURow4-001.json`): reduces `H1.H1Target (anchoredOriginalRealization seed)` to `H345.H1LeavesR22 seed` (`i3GeometryW`, `i4GeometryWR22`, `i5GeometryW` — `i5` proved externally in `lead_h1_i5_chain_r16_cx/r6` and not staged; `i3`, `i4` OPEN; captured by `R4Gap_OwnH1LeavesR22`).
3. **`Poincare4D.RAU.r12_cancellationProduct_on_exchangedChunk_connected`** (`RAURow12`, `build/RAURow12-001.json`): reduces `Nonempty (TriadProduct Xc.triad)` to a certified `Xc : H345.R4.ExchangedChunk F i` (OPEN; captured by `R12Gap_OneChunkExchange`).
4. **`Poincare4D.RAU.r13_ownH7_to_ownBlockCharts_connected`**, **`r13_ownBlockCharts_to_ownProduct_connected`**, **`r13_ownProduct_to_H9_connected`** (`RAURow13`, `build/RAURow13-001.json`): reduce `H9Target` (`Nonempty (M ≃ₜ Sphere4)`) cleanly along `OwnAnchoredH7 → OwnRealizationBlockCharts → OwnRealizationProduct → H9Target` (OPEN; captured by `R13Gap_OwnRealizationBlockCharts`, `R13Gap_OwnRealizationProduct`).
5. **`Poincare4D.RAU.r13_h67Leaves_to_h7Target_connected`** and **`r13_perCertificate_sixLeaves_to_h7Target_connected`** (`RAURow13`, `build/RAURow13-001.json`): reduce `H2R5Port.H7TargetR3 (anchoredOriginalRealization seed)` to `R13Gap_PerCertificateH67Geometry I` — specifically `ExchangeLeaves I.live`, `H6ConsecutiveWindows`, `SharedCutUpperLeaf`, `MovingPieceIncidenceLeaf`, `RetainedUpperLeaf`, `TransferIncidenceLeaf`, `PushedCollarCoverLeaf`, `MovingPiecesEscapeLeaf`, and `ChosenProductGeometryLeaf` (all OPEN).

---

## 4. `REFUTED` statements and soundness findings

This audit lane proved no new refutation theorem (per the audit boundary: prove no geometry). Soundness inspection recorded:
- **Existing refutation verified in Row 5**: `R10FAttackR44.offTower_framedTower_no_markedLift` refutes unconditional `∀ F : R10F.Corrected.FramedTower N Q, Nonempty (ClosedFrame F)` when `F.frame` leaves `range F.intoLevel`; `R5Gap_MarkedStageChoice` therefore includes the necessary hypothesis `range F.frame ⊆ range F.intoLevel`.
- **Soundness refinements recorded in `TRUTH.md`**: `R5Gap_ActualMiddleBConstructed` avoids universal quantification over arbitrary `SmoothFourPiece`s; `R7Gap_H4FramingOnSelectedPackage` avoids false universal quantification over arbitrary `H3.PackageR3` / arbitrary `H4BoundaryPhaseReads` (per `CHECKPOINT.md §7.1(b)`).

---

## 5. `NOT BUILT` material (probes, tables, and environment-blocked scopes)

- **Session 1 groundwork tables (spot-checked and verified in `TRUTH.md` via `dev/probe/runs/010-SpotCheck1/log.txt`)**:
  - `dev/master_stmt.tsv` & `dev/master_stmt_modules.txt` (2364 statement-closure definitions/inductives across 264 modules from `H345MasterR4`, probe `004-MasterStmt2`).
  - `dev/producers.tsv` (master-env producers for selected consumer types, probe `007-Producers2`).
  - `dev/frame_to_lib.tsv`, `dev/scopes.txt`, `dev/q.sh`, and Session 1 probes `001`–`009` in `dev/probe/`.
- **Session 2 verification probes (evidence logs only, not `source/` modules)**:
  - Master-env `#check` + `#print axioms` runs: `010-SpotCheck1`, `011-Row5Check`, `014-Row6Inspect`, `015-Row6Axioms`, `019-Row7Inspect`, `020-Row7Axioms`, `025-Row4Check`, `027-Row12Check`, `031-Row13Check`, and six-module joint audit `036-RAUJointAudit`.
  - External-environment `#check` + `#print axioms` logs:
    - `dev/probe/row6_gpl_check.log` (5 `GPL` targets std3 in `lead_row4_general_position`).
    - `dev/probe/row6_dgp_check.log` (`H1.Handle.DGP.diskGeneralPosition_holds` std3 in `lead_h1_i3_chain_r16`).
    - `dev/probe/row7_r10f_check.log` (`R10F.R44.h4WhitneyFramingCert_of_source_towers` + `relativePhaseRead_nonvacuous_defect_zero` std3 in `lead_row10_frame_r16/continuation7`).
    - `dev/probe/row7_twist_check.log` (`ActualNativeWhitneyTwistCorrectPrescribed.nativeWhitneyTwistCorrectPrescribedTarget_holds` std3 in `actual_native_whitney_twist_correct_prescribed`).
    - `dev/probe/row4_h2k_check.log` (`H2K.a2_on_joint` std3 in `lead_h2_e1_a1_r16/fit`).
    - `dev/probe/row12_b2_check.log` (`B2S.StandaloneR3b.b2s7R3b_holds` + `exists_product_exercised_zero_oneR3b` std3 in `lead_h2_b2_chain_r16/r3b_reviewed/isolation`).
- **Environment-blocked historical October scopes (missing `RelativeAgree.olean`)**:
  - `dev/probe/row5_fulllevel_check.log` (exit 1: `actual_full_level_marked_consumer` cannot re-import `FullLevelMarkedConsumer` due to vanished `RelativeAgree.olean`).
  - `dev/probe/row7_intframing_check.log` (exit 1: `actual_integer_framing_obstruction` cannot re-import `ActualIntegerFraming` due to vanished `RelativeAgree.olean`, though its winding/obstruction machinery compiled transitively inside `row7_twist_check.log`).

---

## 6. What to do next and what the lead must decide

The audit is complete; the 22 named closing statements in `RESIDUALS.md` / `COUNTS.md` replace the unverified ledger percentages. Lead decisions required before dispatching closing lanes:

1. **Row 5 — Raw vs corrected 6-stage unification**: decide whether to prove `R5Gap_RawStageComparison` + `R5Gap_CorrectedRequestRead` OR migrate H3 / `H2R5Port` directly onto `PlacementContractR3.Stage Q 5` (eliminating raw `FiniteBranchingPlumbingTower.Stage` from the active chain), and confirm whether R3 `RetainedGeometry` (`R5Gap_ActualRetainedGeometryR3`) is retired in favor of Row 10 R4's `RetainedGeometryR4`.
2. **Row 6 — Staging H1 I5 & retiring October `ieSet` caps**: decide when to stage accepted `lead_h1_i5_chain_r16_cx/r6` (using `DGP`) into `H345MasterR4`'s environment (`R6Gap_H1I5MasterWiring`), confirm formal retirement of the 7 October `ieSet T v` cap/pairing/finger modules (6.7–6.12, 6.14, all `ORPHAN`), and prioritize `GPL.Global.globalDiskTransversalityTarget` (Row 8 input) vs the three H3 sheet/attachment gaps (`R6Gap_H3OrientedSheetsOnBSystem`, `R6Gap_H3AugmentedOrientation`, `R6Gap_H3CleanPostPassAttachments`).
3. **Row 7 — H3d attaching-framing contract & Row 10 continuation7 reconciliation**: decide the exact revision adding the two-sheet-to-tower attaching-framing comparison (`CHECKPOINT.md §7.1(b)`) to `H3.PackageR3` / `PostPassTowers` and reconciling `R10FFramingCertR44` (`R10F.H4R4.H4Output`, `continuation7`) with `H345.R4.H4Read` (`CorrectedReturnRead`); confirm retirement of `OriginalBoundaryOrientationMain` (7.6) and `ActualOrientedPlumbingSigns` (7.10) (`ORPHAN`), and decide whether `H1`/`H2`/`H3` actually need critical-sphere tubes on `anchoredOriginalRealization seed` (`R7Gap_AnchoredSphereTubes`).
4. **Row 4 — Staging `lead_h2_e1_a1_r16` and keeping H1/H2/Export leaves cleanly split**: decide when to stage `H2K` (`E1`/`A1`/`A2`) into `H345MasterR4` and confirm whether `ActualFilledEndComponents` (4.5) and `OriginalRegularTailPush` (4.6) (`ORPHAN` wrt active frame interfaces) are retired or reused inside `i3`/`i4`.
5. **Row 12 — Retire October smooth one-pair cancellation from the active critical path**: confirm formal retirement of `RelativeCancellationAssembly` and its three predecessors (12.2–12.5, `ORPHAN` wrt `H345MasterR4`), since H6 uses topological `H6CModelFinish` on `ExchangedChunk` (`R12Gap_OneChunkExchange`) and H2 uses `B2S` R3b + `B3a`/`B3b`/`C2`/`D1`/`D2` (`R12Gap_H2HandleCancellationAndSlides`).
6. **Row 13 — Retire `R13.BARE` and drive H6–H7 through `H67AssemblyR4`**: confirm retirement of `ActualProductEndpointUniverse.poincare_of_actual_bare_proper_product` (13.11, `ORPHAN`, superseded by `TopChainTerminal.terminal_of_ownProduct`); all remaining Row 13 work is `R13Gap_PerCertificateH67Geometry` / `R13Gap_OwnH67LeavesR4`.
7. **Historical `RelativeAgree.olean` dependency**: decide whether the two October scopes (`actual_full_level_marked_consumer`, `actual_integer_framing_obstruction`) are formally archived rather than repaired, since neither feeds any active frame directly.
