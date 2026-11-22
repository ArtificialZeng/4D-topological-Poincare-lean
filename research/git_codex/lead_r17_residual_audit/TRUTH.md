# TRUTH — verification of inherited tables and audited statements

## Inherited groundwork from session 1 (2026-11-22 14:15Z–14:35Z)

- **`dev/master_stmt.tsv` and `dev/master_stmt_modules.txt`** (2364 statement-closure constants across 264 non-library modules from `Poincare4D.H345.poincare_of_all_named_leaves_R4`): **SURVIVES (spot-checked)**.
  - Re-checked via `dev/probe/SpotCheck1.lean` (`dev/probe/runs/010-SpotCheck1/log.txt`, exit 0, 15 s): confirmed exact types and `[propext, Classical.choice, Quot.sound]` for `Poincare4D.H345.poincare_of_all_named_leaves_R4` and statement-closure constants `FiniteBranchingPlumbingTower.Stage`, `FiniteKinkMarkedAttachment.Space`, `FramingInvariant.baseCircleLoop`, `H345.R4.H4WhitneyFramingLeaf`, `H345.R2.CassonExtensionLeaf`, `R10F.Corrected.FramedTower`, `R11F.RelativePhaseRead`.
  - Limitation verified from `dev/probe/MasterStmt2.lean`: intentionally walks statement closure only (defs/inductives, excluding theorem proof bodies), so it identifies every consumer interface type demanded by the master frame, not proof-body dependencies.
- **`dev/producers.tsv`** (constants in master-frame imports whose conclusion mentions selected consumer types): **SURVIVES (spot-checked, scope-limited to master-frame environment)**.
  - Re-checked via `010-SpotCheck1`: confirmed exact types and std3 axioms for `OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition`, `OriginalSmoothSphereTubes.exists_original_realization_with_continuous_normal_frames`, `Section10H6.cancellationProductTarget_holds`, `TopChainTerminal.ownProduct_of_blockCharts`.
  - Limitation verified from `dev/probe/Producers2.lean`: scans only modules imported by `H345MasterR4` (plus it misses `H345.R4.H67LeavesR4` and `H7S.H7TargetR3` by name spelling). Accepted theorems in external October/November scopes not imported by `H345MasterR4` must be checked directly in their own scopes.

## Row 5 statement/soundness checks

- **Row 5 `RAURow5` connections**: **SURVIVES (NON-VACUOUS)**.
  - `r5_geometricTower_connected` and `r5_sbDefiningData_connected` are witnessed unconditionally on the actual infinite nonterminal tree `JointAssociation.unary` (`r5_geometricTower_unary_nonvacuous`, `r5_sbDefiningData_unary_nonvacuous`).
- **Row 5 `R5Gap_MarkedStageChoice`**: **REFINED FOR SOUNDNESS**.
  - Unconditional `∀ F : R10F.Corrected.FramedTower N Q, Nonempty (MarkedStageChoice F)` is **FALSE** on off-tower framed towers (`R10FAttackR44.offTower_framedTower_no_markedLift` proves `IsEmpty (ClosedFrame F)` when `F.frame` leaves `range F.intoLevel`). Therefore `R5Gap_MarkedStageChoice` carries the exact necessary hypothesis `range F.frame ⊆ range F.intoLevel`.
- **Row 5 `R5Gap_ActualMiddleBConstructed`**: **REFINED FOR SOUNDNESS**.
  - Avoided universal quantification over an arbitrary `SmoothFourPiece U S` (which may be empty or lack room for an arbitrary tree `Q`); stated directly on the frame's anchored input `H3X.AnchoredH3Input seed labels → ∃ T, H3X.H3aTargetR5 I T`.
- **Row 5 October `FullLevelMarkedConsumer` re-import check**: **ENVIRONMENT-BLOCKED**.
  - `dev/probe/Row5FullLevelCheck.lean` (`dev/probe/row5_fulllevel_check.log`, exit 1) failed in `codex-desk/.../actual_full_level_marked_consumer/environment/environment.json` with `unknown module prefix 'RelativeAgree'` (vanished historical dependency object; historical receipts `FullLevelMarkedConsumer-001.json` and `FullLevelMarkedAudit-001.json` exited 0 on 2026-10-22).

## Row 6 statement/soundness checks

- **Master-frame Row 6 accepted theorems (11 declarations)**: **VERIFIED** via `dev/probe/runs/015-Row6Axioms/log.txt` (exit 0, all std3).
- **External Row 6 accepted theorems (`GPL`, `DGP`)**: **VERIFIED** in their own environments via `dev/probe/row6_gpl_check.log` (5 GPL targets std3; note `GPLDiskRegular.exists_small_regular_on` lives in `Poincare4D.GPL` not `GPL.GPLDiskRegular`) and `dev/probe/row6_dgp_check.log` (`H1.Handle.DGP.diskGeneralPosition_holds`, exit 0, std3).
- **Zero statement-closure usage in master frame**: verified by grepping `dev/master_stmt.tsv` — none of `FiniteSelfTransversality`, `FiniteTripleExclusion`, `Original*Cap*`, or `CapPairing` appears in the statement closure of `poincare_of_all_named_leaves_R4`.
- **`RAURow6.r6_generic_immersion_of_selfTransverse_and_tripleExclusion`**: **SURVIVES (NON-VACUOUS on any smooth 4-manifold `X` with `JFour` boundary)**. Composes `finiteSelfTransversalityTarget_holds` and `finiteTripleExclusionTarget_holds` with explicit homotopy concatenation of `RelativeReplacement`.

## Row 7 statement/soundness checks

- **Master-frame Row 7 accepted theorems (9 declarations)**: **VERIFIED** via `dev/probe/runs/020-Row7Axioms/log.txt` (exit 0, all std3).
- **External Row 7 accepted theorems**:
  - `R10F.R44.h4WhitneyFramingCert_of_source_towers` & `relativePhaseRead_nonvacuous_defect_zero`: **VERIFIED** in `lead_row10_frame_r16/continuation7` (`dev/probe/row7_r10f_check.log`, exit 0, std3).
  - `ActualNativeWhitneyTwistCorrectPrescribed.nativeWhitneyTwistCorrectPrescribedTarget_holds`: **VERIFIED** in `actual_native_whitney_twist_correct_prescribed` (`dev/probe/row7_twist_check.log`, exit 0, std3).
  - `ActualIntegerFramingObstruction.actualIntegerFramingTarget_holds`: **ENVIRONMENT-BLOCKED** in `actual_integer_framing_obstruction` (`dev/probe/row7_intframing_check.log`, exit 1: missing `RelativeAgree.olean`, though its winding/obstruction machinery is transitively verified inside `row7_twist_check.log`!).
- **Soundness check on `R7Gap_H4FramingOnSelectedPackage`**: **REFINED FOR SOUNDNESS**.
  - Universally quantifying `H4WhitneyFramingLeaf M` over arbitrary `Pk : H3.PackageR3 B F` and arbitrary `M : H4BoundaryPhaseReads H` would be **FALSE** (an arbitrary `Pk` lacks the H3d Whitney attaching-framing comparison, `CHECKPOINT.md §7.1(b)`, and an arbitrary `M` may twist the boundary read). Stated existentially/jointly over the selected `(joint, checked, middle, selected, h4, M)` package matching `H345CertificateR4`.


## Row 4 statement/soundness checks

- **Master-frame Row 4 accepted theorems (11 declarations)**: **VERIFIED** via `dev/probe/runs/025-Row4Check/log.txt` (exit 0, all std3).
- **External Row 4 accepted theorem (`H2K.a2_on_joint`)**: **VERIFIED** in `codex-3/.../lead_h2_e1_a1_r16/fit` via `dev/probe/row4_h2k_check.log:1-8` (std3; `H2K.joint_frontier_marked` lives in `H2KJointFrontier`, not imported by `H2KJointLayout`/`H2KRoundedAdapter`).
- **Row 4 `RAURow4` connections**: **SURVIVES (NON-VACUOUS)** via `build/RAURow4-001.json` (exit 0, 0 warnings). `r4_original_to_anchored_connected` unconditionally inhabits `OriginalRealization U` and `stagesMeetFrontier (anchoredOriginalRealization seed)` for any `M ≃ₕ Sphere4` and `p : M`.
- **`ActualFilledEndComponents` and `OriginalRegularTailPush`**: both compile cleanly on the live `OriginalRealization U` (`025-Row4Check`), but neither module appears in `dev/master_stmt_modules.txt` (classified `ORPHAN` relative to active frame interfaces).


## Row 12 statement/soundness checks

- **Master-frame Row 12 accepted theorems (5 declarations)**: **VERIFIED** via `dev/probe/runs/027-Row12Check/log.txt:1-18` (all 5 std3; `ExchangeTopLeaf`/`ExchangeChartLeaf` are fields of `H67.R4.ExchangeLeaves`, not top-level declarations).
- **External Row 12 accepted theorems (`B2S.StandaloneR3b`)**: **VERIFIED** in `codex-3/.../lead_h2_b2_chain_r16/r3b_reviewed/isolation` via `dev/probe/row12_b2_check.log` (exit 0, both `exists_product_exercised_zero_oneR3b` and `b2s7R3b_holds` std3).
- **Row 12 `RAURow12` connections**: **SURVIVES** via `build/RAURow12-001.json` (exit 0, 0 warnings). `r12_cancellationProduct_on_exchangedChunk_connected` directly connects `cancellationProductTarget_holds` to `ExchangedChunk F i` (mirroring `H345H6R4.lean:104`).
- **October smooth one-pair cancellation (`RelativeCancellationAssembly` + predecessors)**: compiles in `union_r3` (`r12_smooth_onePair_cancellation_compiled`), but has **zero consumers in `H345MasterR4`** — superseded by topological `H6CModelFinish` on post-Whitney `ExchangedChunk` and inapplicable to H2's `B2S.MorseState` 0/1 & 4/5 cancellation.


## Row 13 statement/soundness checks

- **Master-frame Row 13 accepted theorems (11 declarations)**: **VERIFIED** via `dev/probe/runs/031-Row13Check/log.txt` (exit 0, all 11 std3, including `ProperExhaustionProduct`, `CompactBlockStage`, `TopChainTerminal`, `H7S`, `H67.R4.h67At_of_exchange_leaves_R4`, `H345.poincare_of_all_named_leaves_R4`, and superseded `ActualProductEndpointUniverse.poincare_of_actual_bare_proper_product`).
- **Row 13 `RAURow13` connections**: **SURVIVES** via `build/RAURow13-001.json` (exit 0, 0 warnings). `r13_perCertificate_sixLeaves_to_h7Target_connected` explicitly verifies that the conjunction `R13Gap_PerCertificateH67Geometry I` implies `H2R5Port.H7TargetR3 (anchoredOriginalRealization seed)`.
- **Superseded bare-product binder (`ActualProductEndpointUniverse.poincare_of_actual_bare_proper_product`)**: verified std3 in `031-Row13Check`, absent from `H345MasterR4` and `dev/master_stmt_modules.txt`; superseded by `TopChainTerminal.terminal_of_ownProduct`.

## Joint six-module gate self-audit

- **Joint import + axiom/safety check (`dev/probe/RAUJointAudit.lean`)**: **PASS** (`dev/probe/runs/036-RAUJointAudit/log.txt`, exit 0, 16 s).
  - Imports all six official modules together (`RAURow5`, `RAURow6`, `RAURow7`, `RAURow4`, `RAURow12`, `RAURow13`) under `environment/environment.json`.
  - Checked all `TOTAL_RAU_DECLS=47` declarations under `Poincare4D.RAU.*`: `BAD_COUNT=0` (every declaration is safe, has zero `_unsafe_rec` constants, and uses only `[propext, Classical.choice, Quot.sound]`).
- **Static hygiene & receipt SHA256 verification**: all 6 files in `source/` (`RAURow4.lean` 80 lines, `RAURow5.lean` 115 lines, `RAURow6.lean` 146 lines, `RAURow7.lean` 104 lines, `RAURow12.lean` 71 lines, `RAURow13.lean` 97 lines) match their latest official exit-0 receipts in `build/` (`source_sha256` exact match) with zero forbidden tokens.
