# LEAD-R18-SCOUT-RESIDUAL — Ledger Connections, Bridges, H6–H7, Row 11

Today's update: H1 is CLOSED and assembled with `H345MasterR4` in ACCEPTED scope `codex-2/.../lead_r18_h1_asm_c/u1` (`H1AAssembly.lean`: `Poincare4D.H1A.exists_anchored_h1Target`, `ownH1LeavesR22_holds`, `poincare_of_named_leaves_R4_h1_closed`, std3; master open leaves `49 → 46`). Paths omit `/Users/zeng/Lean4D-worktrees/` prefix where shortened.

## 1. Non-compiled connections by ledger row (23 GAP + 6 ORPHAN)

Classes: **(S)** staging only; **(B)** needs one of the 3 bridges; **(L)** needs open leaf of another lane; **(M)** statement mismatch.

### Row 4 (3 GAP, 1 ORPHAN)
- **R4-G1** `Poincare4D.H1A.ownH1LeavesR22_holds` (`H1AAssembly`, `codex-2/.../lead_r18_h1_asm_c/u1`) → `H345.OwnH1LeavesR22` (`H345Leaves`): **(S) CLOSED TODAY in `u1`** (at R17: `i5` was staging-only, `i3`/`i4` open; all 3 now proved and wired to `H345MasterR4`).
- **R4-G2** `Poincare4D.H2K.a2_on_joint` (`H2KJointLayout`, `codex-3/.../lead_h2_e1_a1_r16/fit`; companion `E1`/`A1`) → `H345.OwnH2LeavesR2` / `H345.H2Read` (`H345Leaves`): **(S)+(L)** — not on `H345MasterR4` `LEAN_PATH`, and parametric in arbitrary `B, X : ℕ → RelTriad U`; H2 leaves (`B1, C1, B2–D2, A3, A4, B4, E2, E1Between, C3, rank`) open.
- **R4-G3** Row 4 Morse/level-band lib (4.1–4.10, `union_r3`) → `H345.R3.ExportDraft` + `H345.R4.ExportChecks` (`H345JointR3`/`H345SelectedR4`): **(L)** — Export leaves (`MIDDLE`, `FLOW`, `SUPPORT`, `ORBITS`) open.
- **R4-O1 [ORPHAN]** `ActualFilledEndComponents.original_filled_component_meets_both_ends` (4.5) & `OriginalRegularTailPush.original_regular_tail_push` (4.6) (`union_r3`) → active frames: **(M)** — `filledHull`/`InstantTailPush` unrequested by active interfaces.

### Row 5 (7 GAP, 0 ORPHAN)
- **R5-G1** `ActualOffLimitStage.retainedIntoOffLimit_smoothEmbedding` (`ActualOffLimitRetainedSmooth`, `integration/.../lead_casson_actual_off_limit_smooth_atlas`) + `CorrectedPresentation.actual_retained_dense` (`ActualRetainedDensity`, `integration/.../lead_casson_actual_retained_chart_family`) → `PlacementContractR3.RetainedGeometry (actualSBDefiningData T hT)` (`PlacementGeometryR3`): **(M)** — proves `offLimit ⊆ actualRegularLocus`, not R3 `regular_eq` (Row 10 R4 uses weakened `RetainedGeometryR4`).
- **R5-G2** Model finite stages `Stage Q 5` (5.1–5.5, `union_r3`) → `PlacementContractR3.RawStageComparison Q` (`RawComparisonTargetR3`): **(B)** — Bridge #1 (`rawStageComparisonTarget`); no `Stage Q 5 ≃ₜ FiniteBranchingPlumbingTower.Stage Q 5`.
- **R5-G3** Model finite stages `Stage Q 5` (5.1–5.5, `union_r3`) → `H345.R2.CorrectedRequestRead ρ` (`H345PlacementR2`): **(B)** — Bridge #2 (`CorrectedRequestRead`); no raw `ThreadingRequestR3` → `R10F.Corrected.Request` converter.
- **R5-G4** `ActualFullLevelMarkedConsumer.fullLevelMarkedTarget_holds` (`FullLevelMarkedConsumer`, `integration/.../actual_full_level_marked_consumer`) → `H2R5Port.RawMiddleR3.Bconstructed`/`Bthread` (`H2R5PortPhases`), `H3X.H3aTargetR5` (`H3XStatementsR5`): **(M)+(L)** (+ env broken: missing `RelativeAgree.olean`) — 1-stage raw `FiniteKinkPlumbing.Space` in raw `FullLevel` (conditional on `TubeArcData` + disk `D`), vs 6-stage `TowerFamily (N i 7)` + `Bthread` in modified `SmoothFourPiece`s (H3a lane).
- **R5-G5** `FullLevelMarkedConsumer.fullLevelMarkedTarget_holds` (5.12) → `H2R5PortBridge.PostPassTowers`/`postPassTowerTarget` (`H2R5PortPostPassTower`), `ThreadingContract.ActualFramedTower` (`ThreadingReturnTarget`): **(M)+(L)** (+ missing `RelativeAgree.olean`) — 1-stage vs 6-stage in `T.M2 i` + `WhitneyAttachment` + collar extension (H3d lane).
- **R5-G6** `R10F.Corrected.Model.unary_wide_closedFrame` / `closedFrameOnCorrectedStage` (`R10FCorrectedModel`, `codex-4/.../lead_row10_frame_r16/continuation3`) → `R10F.Corrected.MarkedStageChoice F` (`R10FCorrectedRequest`) / `AdmissibleCollar` (`ControlledSBPlacementTargetR3`): **(M)+(L)** — identity model on abstract `Stage Q 5`, not actual on-tower `FramedTower` in `W U` (Row 10/H4). **Attacked**: off-tower version REFUTED by `R10FAttackR44.offTower_framedTower_no_markedLift` (`RAURow5.R5Gap_MarkedStageChoice` adds `range F.frame ⊆ range F.intoLevel`).
- **R5-G7** Row 5 finite-stage lib → `H345.R2.CassonExtensionLeaf Pk` (`H345PhaseR2`): **(L)** — open H3 Casson isotopy extension on `N i 7 \ N i 1`.

### Row 6 (5 GAP, 2 ORPHAN)
- **R6-G1** `H1.Handle.DGP.diskGeneralPosition_holds` (`DGPConclusion`, `codex-2/.../lead_h1_i3_chain_r16`) via `I5X.i5GeometryW_holds` (`I5XCircleClosure`, `codex-2/.../lead_h1_i5_chain_r16_cx/r6`) → `H345.H1LeavesR22.i5` (`H345Leaves`): **(S) CLOSED TODAY in `u1`** (`Poincare4D.H1A.ownH1LeavesR22_holds`).
- **R6-G2** `GPL.{translation,freeLoop,supported,loop}AvoidanceTarget_holds`, `GPL.diskTransversalityTarget_holds` (`GPLAvoidance`/`GPLSupported`/`GPLDisk`, `codex/.../lead_row4_general_position`) → `GPL.Global.globalDiskTransversalityTarget` (`GPLGlobalStatements`, for Row 8 A9/B4a/B8c): **(B)** (+ staging: outside `H345MasterR4` `LEAN_PATH`) — Bridge #3; atlas induction `GPLInduct` from `ℂ × ℂ` to `IntersectionAmbient` unproved.
- **R6-G3** 6.2–6.6 (`FiniteSelfTransversalityFinal`, `FiniteTripleExclusionFinal`, `ControlledTripleCore`, `ProtectedCrossingTripleCore`, `union_r3`) → `H3.OrientedSheets` / `H3.BSystemR2.sheets` (`H3TargetR2`): **(M)+(L)** — single `ℂ → X` maps vs finite `Sphere2 → T.N i 7` families with `BSystemR2`, `TowerCoverage`, `Pi1Negligible` (H3a lane).
- **R6-G4** 6.2–6.6 (`union_r3`) → `H3.AugmentedOrientation` + `Agrees` (`H3TargetR2`): **(M)+(L)** — single-map perturbations vs oriented transverse `T.Xsystem i` immersions in `T.M2 i` matching `T.unverifiedCoefficients i` (H3c lane).
- **R6-G5** 6.2–6.6 (`union_r3`) → `H2R5PortBridge.WhitneyPair` (`H2R5PortPostPassTower`) + `H3.CleanAttachment` (`H3TargetR2`): **(M)+(L)** — vs clean embedded Whitney arcs & shadow annuli avoiding sheets/towers in `T.M2 i` (H3d lane).
- **R6-O1, O2 [ORPHAN]** 6.7–6.12 (`Original*Cap*`, `CapPairingCore`, `union_r3`) & 6.14 (`ActualOriginalCapFingerJointData.pairPreparation_of_label`, `codex-2/.../lead_cap_finger_r12`, PARKED) → active frames: **(M)** — superseded October `ieSet T v` ambient.

### Row 7 (3 GAP, 1 ORPHAN)
- **R7-G1** `OriginalSmoothSphereTubes.exists_original_realization_with_continuous_normal_frames` (`ActualOriginalNormalFrameGeometry`, `integration/.../actual_original_normal_frames_peer`, `union_r3`) → universal `anchoredOriginalRealization seed` in `H345MasterR4`: **(M)** — existential in `U, R`, vs universal over `seed : OriginalRealization U` + re-anchoring.
- **R7-G2** `SmoothNormalFrameFinal` (7.5, `union_r3`), `ActualIntegerFraming` (7.9, missing `RelativeAgree.olean`), `NativeWhitneyTwistCorrectPrescribedMain` (7.11, `integration/.../actual_native_whitney_twist_correct_prescribed`, outside master env) → `H345.R4.H4BoundaryPhaseReads H` (`H345FramingR4`): **(M)+(L)** (+ staging) — `DiskNormalQuotient` of smooth `ℂ → X` immersion vs `RelativePhaseRead` of returned `CompactHandle` + `WhitneyAttachment` shadow (H4 / Row 11 measured-frames leaf).
- **R7-G3** 7.11 + `R10F.R44.h4WhitneyFramingCert_of_source_towers` (`R10FFramingCertR44`, `codex-4/.../lead_row10_frame_r16/continuation7`) → `H345.R4.H4WhitneyFramingLeaf M` + `CalibratedAtlasLeaf M` (`H345FramingR4`): **(S)+(M)+(L)** — `continuation7` not staged into `r4`; interface mismatch (`R10F.H4R4.H4Output` raw stage vs `H345.R2.H4Read` corrected stage); H3d lacks `SourceTowerFramingRead` (`defect = 0`, `CHECKPOINT.md §7.1(b)`); `CalibratedAtlasLeaf` open in Row 11. **Attacked**: universal quantification over arbitrary `Pk`/`M` is FALSE (`TRUTH.md:38`).
- **R7-O1 [ORPHAN]** `OriginalBoundaryOrientationMain` (7.6, `ieSet T v`) & `ActualOrientedPlumbingSigns` (7.10, `CompatiblePlumbingData`) → active frames: **(M)** — superseded by `IntersectionAmbient` + `intersectionSign`.

### Row 12 (2 GAP, 1 ORPHAN)
- **R12-G1** `Section10H6.cancellationProductTarget_holds` (`H6CModelFinish`, `union_r3`) → `H345.R4.oneChunkExchangeTarget F i` (`H345H6R4`): **(L)** — already consumes `ExchangedChunk`, but building `ExchangedChunk` is H6–H7 Leaf 1 (`ExchangeLeaves`).
- **R12-G2** `B2S.StandaloneR3b.b2s7R3b_holds` (12.6) & `exists_product_exercised_zero_oneR3b` (12.7) (`B2CProductZeroOneExerciseR3b`, `codex-3/.../lead_h2_b2_chain_r16/r3b_reviewed/isolation`) → `H2F.{B2Target, B3aTargetR2, B3bTargetR2, C2Target, D1TargetR2, D2Target}` (`H2FFrame`/`H2FFrameR3`): **(S)+(L)** — outside `H345MasterR4` `LEAN_PATH`, and only proves `B2S4`/`5`/`7` on admissible inputs (`B2S1/2/3/6/8` and `B3a/b, C2, D1, D2` open on actual rounded slabs).
- **R12-O1 [ORPHAN]** `ActualRelativeCancellationAssemblyProof.relativeCancellationAssemblyTarget_holds` (12.2 + 12.3–12.5, `union_r3`) → active frames: **(M)** — smooth one-pair 2/3 cancellation on literal sublevels of `R.function`.

### Row 13 (3 GAP, 1 ORPHAN)
- **R13-G1** Row 13 engines 13.1–13.10 → `H345.R4.OwnH67LeavesR4 K` (`H345MasterR4`): **(L)** — H6–H7 universal contract open.
- **R13-G2** `H67.R4.h67At_of_exchange_leaves_R4` (`H67AssemblyR4`) → per-certificate 6 H6–H7 leaves (`RAURow13.R13Gap_PerCertificateH67Geometry`): **(L)** — H6–H7 lane open.
- **R13-G3** Row 13 engines 13.1–13.7 → `TopChainTerminal.{OwnRealizationBlockCharts, OwnRealizationProduct}` (`TopChainTerminal`): **(L)** — auto-closes once `OwnAnchoredH7` (H2 + H3–H5 + H6–H7) closes.
- **R13-O1 [ORPHAN]** `ActualProductEndpointUniverse.poincare_of_actual_bare_proper_product` (13.11, `union_r3`) → `H345MasterR4`: **(M)** — superseded by `TopChainTerminal.terminal_of_ownProduct`.

## 2. (S) connections ordered by cheapness & effect of H1 closure (`u1`)

1. **R6-G1 + R4-G1 (`R6Gap_H1I5MasterWiring` / `OwnH1LeavesR22`) — ALREADY CLOSED (cost 0)**: `u1/source/H1AAssembly.lean` proves `ownH1LeavesR22_holds : H345.OwnH1LeavesR22` and `poincare_of_named_leaves_R4_h1_closed` via `dg_symlink_union` (`H1` + `H345MasterR4`).
2. **R4-G2 (`H2K.a2_on_joint` + `E1`/`A1` in `lead_h2_e1_a1_r16/fit`) — CHEAPEST NEW (S), UNLOCKED BY H1 CLOSURE**: `a2_on_joint (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) : A2TargetR2 (jointLayout O B X) (jointSlabs O B X) (jointPush O B X)` (`H2KJointLayout.lean:86`). Because `u1` now supplies unconditional `O : AnchoredOutput seed` for every `seed` in the same env as `H345MasterR4`, staging `lead_h2_e1_a1_r16/fit` into `u1` yields an immediate actual-`O` adapter for `(E1, A1, A2)` (parametric in `B, X`; audit proposes only full `R4Gap_OwnH2LeavesR2 : H345.OwnH2LeavesR2 labels`).
3. **R12-G2 (`B2S.StandaloneR3b.b2s7R3b_holds` in `lead_h2_b2_chain_r16/r3b_reviewed/isolation`) — PARTIAL (S)+(L)**: staging into `u1` co-locates `B2S4`/`5`/`7` with `H345MasterR4` (no full `B2Target` adapter until `B2S1/2/3/6/8` close; audit proposes full `R12Gap_H2HandleCancellationAndSlides`).
4. **R7-G3 (`R10F.R44.h4WhitneyFramingCert_of_source_towers`, `continuation7`) — NOT pure (S)**: also blocked by `H4Output`-vs-`H4Read` mismatch (Bridge #2) and missing H3d `SourceTowerFramingRead` (audit proposes joint `R7Gap_H4FramingOnSelectedPackage`).

## 3. The three bridges

1. **`Poincare4D.PlacementContractR3.rawStageComparisonTarget`** (`codex-3/.../lead_placement_contract_r3/source/RawComparisonTargetR3.lean:10-14`; `RAURow5.R5Gap_RawStageComparison`):
   - Type: `∀ Q : LevelTree, Nonempty (RawStageComparison Q)` where `RawStageComparison Q` has `e : Stage Q 5 ≃ₜ FiniteBranchingPlumbingTower.Stage Q 5` and `root_eq : ∀ a, e (rootMark Q 5 a) = Consumers.rootAttaching Q 5 a`.
   - Missing: no homeomorphism between corrected `Stage Q 5` and raw `FiniteBranchingPlumbingTower.Stage Q 5` preserving root marks.
   - **Self-contained? YES** — pure model-space homeomorphism in `union_r3`; zero open leaves from other lanes (subject to lead decision #1: prove vs migrate H3 off raw stages).
2. **`Poincare4D.H345.R2.CorrectedRequestRead`** (`codex-2/.../lead_h7_first_seam_r16/source/H345PlacementR2.lean:20-32`; universal form `RAURow5.R5Gap_CorrectedRequestRead : ∀ ... (ρ : H2R5Port.ThreadingRequestR3 R S₀ S₁ Q), Nonempty (H345.R2.CorrectedRequestRead ρ)`):
   - Type: `structure CorrectedRequestRead (ρ : ThreadingRequestR3 R S₀ S₁ Q)` carrying `corrected : R10F.Corrected.Request R S₀ S₁ Q` with `flow_eq`, `protected_eq`, `radius_eq`, `source_cut`, `target_cut`, `source_mark`, `target_mark` preserving both `OpenCollar` frames.
   - Missing: no producer converts raw `ThreadingRequestR3` into `R10F.Corrected.Request` preserving cuts and collar marks.
   - **Self-contained? CONDITIONAL** — for arbitrary raw `ρ`, needs a collar-compatible stage comparison (stronger than `root_eq` of Bridge #1); alternatively bypassed by constructing corrected requests directly in H3 (lead decision #1).
3. **`Poincare4D.GPL.Global.globalDiskTransversalityTarget`** (`codex/.../lead_row4_general_position/source/GPLGlobalStatements.lean:136-140`):
   - Type: `∀ (X A B : Type*) [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B] (M : IntersectionAmbient X) (D : Geometry M) (f : C(A, X)) (g : C(B, X)) (S : ImmersedSurface M f) (T : ImmersedSurface M g) (P : Problem D S T) (ε : ℝ), 0 < ε → Nonempty (Result P ε)`.
   - Missing: finite-atlas cover induction (`GPLInduct`) from the 5 proved local `ℂ × ℂ` GPL theorems to `IntersectionAmbient X` (plus staging onto `H345MasterR4` `LEAN_PATH`).
   - **Self-contained? YES** — all 5 local Euclidean prerequisites are proved (std3) in `lead_row4_general_position`; independent of H1–H7/Row 11; feeds Row 8 (A9, B4a, B8c).

## 4. H6–H7: the 6 open leaves of `MASTER_R4.md`

Assembled by `H67.R4.h67At_of_exchange_leaves_R4` (`codex-2/.../lead_h7_first_seam_r16/r4/source/H67AssemblyR4.lean:86-96`):
1. **Exchange**: `H67.R4.ExchangeLeaves I.live` (`H67ExchangeR4.lean:114-119`) — `side : ∀ i, SideRetentionLeaf (B.core.raw.z i) (F.removed i) (F.added i)` (`pre.side ⊆ exchangedCarrier ...`), `faces : ∀ i, ExchangeFaceData ...`, `top : ∀ i, TopCertificate (ExchangeTriadAt ...)`, `charts : ∀ i, ExchangeChartRead F i (ExchangeTriadAt ...)`. **Inputs**: `I.live : H345.R4.Action I.h3 I.h4`.
2. **Incidence**: `H7S.R3.ExchangeIncidenceLeaf (exchangeFamily_of_h56 I.live L)` (`H67AssemblyR4.lean:66-72`) — H2-only `adj : H2F.H6ConsecutiveWindows C.frame.windows`, `cut : H67.R3.SharedCutUpperLeaf C.frame.layout` (`H67IncidenceR3.lean:21`, common-frontier points off shared sides lie in both uppers), `moving : H67.R3.MovingPieceIncidenceLeaf C.frame.carving C.frame.push` (`:29`, off-side parity & upper on `movingPieces`), PLUS exchange-dependent `ends : H67.R4.RetainedUpperLeaf I.live L` (`H67AssemblyR4.lean:30`) & `transfer : H67.R4.TransferIncidenceLeaf I.live L` (`:34`). **Inputs**: H2 `C.frame` + (`I.live`, Leaf 1 `L`).
3. **Cover**: `H7S.AmbientCoverLeaf ...`, reduced by `H67.R4.cover_of_h2` (`H67AssemblyR4.lean:74-78`) to `adj : H6ConsecutiveWindows C.frame.windows` + `cover : H67.R3.PushedCollarCoverLeaf C.frame.carving` (`∀ x ∈ range S.collar.map, ∃ i, x ∈ (L.Z i).carrier`, `H67WindowSupportR3.lean:86-87`). **Inputs**: H2 `C.frame.{windows,carving}` ONLY.
4. **Local finiteness**: `H7S.LocalFinitenessLeaf ...`, reduced by `H67.R4.localFiniteness_of_h2` (`H67AssemblyR4.lean:80-84`) to `escape : H67.R3.MovingPiecesEscapeLeaf C.frame.carving C.frame.push` (`LocallyFinite (movingPieces S push)`, `H67WindowSupportR3.lean:102-103`). **Inputs**: H2 `C.frame.{carving,push}` ONLY.
5. **Seam pasting** & **6. Itinerary remainder**: Jointly `H67.R3.ChosenProductGeometryLeaf (exchangeFamily_of_h56 I.live L) inc cover finite` (`H67LiveAssemblyR3.lean:51-54`: `∃ p : ProductFamily C, Nonempty (RootedTrajectoryGeometry (exchangeSystem C p cover finite) inc)`). Inside `RootedTrajectoryGeometry` (`:27-40`):
   - **Leaf 5** (`H67RootedPastingR3.lean:40-80`): `stop : Stops S`, `bottomRead : BottomReadLeaf S`, `roots : OddRootSourcesLeaf S`, `agreement : EvenSideEndpointAgreement S stop`.
   - **Leaf 6** (`H67RootedItineraryR3.lean:15-64`): `evenRoot : EvenLowerPhysicalLeaf S`, `positive : EvenStopPositiveLeaf S stop`, `incomingBeforeOne : IncomingStopBeforeOneLeaf S stop`, `exits : EvenEarlyExitLeaf S stop`, `sides : NormalizedSideAgreement S mark (finalStops _ stop)`, `unique : RemainingMarkCollisions S mark (finalStops _ stop)`.
   - **Inputs**: Leaves 1–4 + same chosen `p : ProductFamily C` & `stop : Stops S`.
- **Independence & attacks**: H2-layout subleaves (`adj`, `cut`, `moving`, **Leaf 3** `cover`, **Leaf 4** `escape`) are **mutually independent** and independent of `I.live`/Leaf 1 (`adj` shared by Leaves 2 & 3). **Leaf 1** needs `I.live` (independent of Leaves 2–6); **Leaf 2's** `ends`/`transfer` depend on Leaf 1; **Leaves 5 & 6** depend on Leaves 1–4 and share `(p, stop)`. (`MASTER_R4.md:42-43` advises fixing `I.live` & `L` before overlap/cover/escape/trajectory; `:62-68` notes finite support REFUTES H345–H67 with ambient cover, and H3d excludes positive regular segments with both ends in `N7` — status on canonical layout OPEN.)

## 5. Row 11: 10 open leaves (`continuation6/LEAVES_ROW11.md` & `NONVACUITY.md`)

All leaves are indexed universally by supplied `C : CanonicalReturns seed` (actual witness stays upstream by lead decision, `NONVACUITY.md:3`). `R11FUniversalFrameR3.lean:82-91` & `R11FFramedCanonicalR3.lean:17-28`:
- **Independent now (parametric in `C`, or `C` + defined interface)**:
  1. **Measured frames** `H4BoundaryPhaseReads C.h3 C.h4` (`R11FH4FramingLeaf.lean:40`) — inputs: `C` only. **Attacked**: `canonicalB_full_read_and_framing_allow_uncalibrated` shows arbitrary measured tubes with same ray/winding/domain cannot suffice.
  2. **B calibrated atlas** `∀ i j, CalibratedAtlasInput (M.b i j) _ (C.bFirst i j) (C.bSecond i j)` (`R11FFramedCanonicalR3.lean:19`) — inputs: `C, M`; reduced via `canonicalB_calibratedAtlas_of_shadowLink` (`R11FShadowBridge.lean:174`) to `CanonicalBOpenEnds` + `CanonicalBShadowLink` (`canonicalB_separated_end_rooms` proved).
  3. **X calibrated atlas** `∀ i j, CalibratedAtlasInput (M.x i j) _ (C.xFirst i j) (C.xSecond i j)` (`R11FFramedCanonicalR3.lean:21`) — inputs: `C, M` (`C.h4.Xshadow` accepted).
  4. **Signed plus comparison** `CanonicalPlusComparison b` (`R11FUniversalFrameR3.lean:25`) — inputs: `C, b : CanonicalBAction C`; reduced via `canonicalPlusComparison_of_exitPatches` / `of_pointwise` / `pointwiseExit_of_finiteLevelHit` (needs changed-cap signed passage & finite hit to `T.M2 i`).
  5. **Minus transport** `CanonicalMinusTransport b` (`R11FUniversalFrameR3.lean:17`) — inputs: `C, b`; `canonical_minusSource_clear` proved; reduced via `canonicalMinusTransport_of_core` (using delivered `DirectFlowR3`) or `of_pointwise` / `of_exitPatches`. **Attacked**: `model_delta_and_clearance_do_not_give_minus` shows clearing+delta alone do not suffice.
  6. **Shared disjoint rooms** `CanonicalRooms C A` (`R11FCanonicalR3.lean:20`) — workable parametrically over `A : CanonicalChartFamily C` (concretely consumes `A := canonicalChartsOfH4Framing C M framing geometry`).
- **Dependent / upstream-blocked**:
  7. **H4 Whitney framing** `H4WhitneyFramingLeaf C.h3 C.h4 M` (`R11FH4FramingLeaf.lean:53`) — **UPSTREAM-OWNED (H3d + Row 10)** per `NONVACUITY.md:30` & `LEAVES_ROW11.md:16`.
  8. **Shared ambient extensions** `CanonicalExtensions C A` (`R11FCanonicalR3.lean:21`) — depends on `A` and `CanonicalRooms C A`.
  9. **Moved belt embedding** `CanonicalMovedEmbedding L` (`R11FUniversalFrameR3.lean:46`) — depends on `L := canonicalWindowsOfMoved b minus plus` (Leaves 4 & 5 above).
  10. **Moved belt pairing** `CanonicalMovedPairing x L` (`R11FUniversalFrameR3.lean:51`) — depends on `b, x : CanonicalXSide C b, L`; reduced to `CanonicalCapCrossingComparison x L` (`R11FProtectedCrossings.lean:40`; unchanged-arc crossings & `fixed_cap_avoids_pullback` proved).

## 6. Verbatim decisions asked of the lead

From `claude-q/research/git_codex/lead_r17_residual_audit/HANDOFF.md`:
- **L102**:
> 1. **Row 5 — Raw vs corrected 6-stage unification**: decide whether to prove `R5Gap_RawStageComparison` + `R5Gap_CorrectedRequestRead` OR migrate H3 / `H2R5Port` directly onto `PlacementContractR3.Stage Q 5` (eliminating raw `FiniteBranchingPlumbingTower.Stage` from the active chain), and confirm whether R3 `RetainedGeometry` (`R5Gap_ActualRetainedGeometryR3`) is retired in favor of Row 10 R4's `RetainedGeometryR4`.
- **L103**:
> 2. **Row 6 — Staging H1 I5 & retiring October `ieSet` caps**: decide when to stage accepted `lead_h1_i5_chain_r16_cx/r6` (using `DGP`) into `H345MasterR4`'s environment (`R6Gap_H1I5MasterWiring`), confirm formal retirement of the 7 October `ieSet T v` cap/pairing/finger modules (6.7–6.12, 6.14, all `ORPHAN`), and prioritize `GPL.Global.globalDiskTransversalityTarget` (Row 8 input) vs the three H3 sheet/attachment gaps (`R6Gap_H3OrientedSheetsOnBSystem`, `R6Gap_H3AugmentedOrientation`, `R6Gap_H3CleanPostPassAttachments`).
- **L104**:
> 3. **Row 7 — H3d attaching-framing contract & Row 10 continuation7 reconciliation**: decide the exact revision adding the two-sheet-to-tower attaching-framing comparison (`CHECKPOINT.md §7.1(b)`) to `H3.PackageR3` / `PostPassTowers` and reconciling `R10FFramingCertR44` (`R10F.H4R4.H4Output`, `continuation7`) with `H345.R4.H4Read` (`CorrectedReturnRead`); confirm retirement of `OriginalBoundaryOrientationMain` (7.6) and `ActualOrientedPlumbingSigns` (7.10) (`ORPHAN`), and decide whether `H1`/`H2`/`H3` actually need critical-sphere tubes on `anchoredOriginalRealization seed` (`R7Gap_AnchoredSphereTubes`).
- **L105**:
> 4. **Row 4 — Staging `lead_h2_e1_a1_r16` and keeping H1/H2/Export leaves cleanly split**: decide when to stage `H2K` (`E1`/`A1`/`A2`) into `H345MasterR4` and confirm whether `ActualFilledEndComponents` (4.5) and `OriginalRegularTailPush` (4.6) (`ORPHAN` wrt active frame interfaces) are retired or reused inside `i3`/`i4`.
- **L106**:
> 5. **Row 12 — Retire October smooth one-pair cancellation from the active critical path**: confirm formal retirement of `RelativeCancellationAssembly` and its three predecessors (12.2–12.5, `ORPHAN` wrt `H345MasterR4`), since H6 uses topological `H6CModelFinish` on `ExchangedChunk` (`R12Gap_OneChunkExchange`) and H2 uses `B2S` R3b + `B3a`/`B3b`/`C2`/`D1`/`D2` (`R12Gap_H2HandleCancellationAndSlides`).
- **L107**:
> 6. **Row 13 — Retire `R13.BARE` and drive H6–H7 through `H67AssemblyR4`**: confirm retirement of `ActualProductEndpointUniverse.poincare_of_actual_bare_proper_product` (13.11, `ORPHAN`, superseded by `TopChainTerminal.terminal_of_ownProduct`); all remaining Row 13 work is `R13Gap_PerCertificateH67Geometry` / `R13Gap_OwnH67LeavesR4`.
- **L108**:
> 7. **Historical `RelativeAgree.olean` dependency**: decide whether the two October scopes (`actual_full_level_marked_consumer`, `actual_integer_framing_obstruction`) are formally archived rather than repaired, since neither feeds any active frame directly.

From `codex-2/research/git_codex/lead_r18_h1_asm_c/u1/HANDOFF.md` (`MASTER_R4.md`, `RESIDUALS.md`, `LEAVES_ROW11.md`, `NONVACUITY.md` contain no separate lead-decision requests):
- **L108**:
> 1. **Run the acceptance gate on the nested scope** `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r18_h1_asm_c/u1` (relative path `research/git_codex/lead_r18_h1_asm_c/u1` in `codex-2`), which carries `u1/environment/environment.json` (`u1/environment/dg_symlink_union` + `M4` before remaining H1 union).
- **L109**:
> 2. **Practical timing note for `mkgate.py` on this union**: importing `H1AAssembly` takes ~206 s on today's loaded machine, and each interpreted `v.value.getUsedConstants` closure walk over the combined ~140k-constant H1+M4 graph takes ~230 s (`004-AuditH1A` hit 905 s when running 3 full walks back-to-back in one file). Running `mkgate.py` with 1–2 `--expect`/`check` walks per invocation (or bumping `max_seconds` above 900 s in `mkgate.py` if all 3 walks run in one gate file) avoids a false watchdog timeout.
- **L110**:
> 3. **Downstream dispatch**: H1 is now completely closed (`H1 open leaves: 3 → 0`) and `OwnH1LeavesR22` is eliminated from the R4 master frame (`poincare_of_named_leaves_R4_h1_closed`); all remaining open work lies in H2 (`20`), H3–H5 (`20`), and H6–H7 (`6`) on the canonical anchored output `O : AnchoredOutput seed` supplied unconditionally by `exists_anchored_h1Target` / `ownH1LeavesR22_holds`.
