# Top-Down Critical Path to `poincare_4d_topological` (2026-11-21)

Basis: integration baseline `32ca0c1273` (pause of 2026-11-19 after 250 Codex-led commits, 213 changed scopes, 170 CLI tasks in `integration/coord/resumptions/20261118-return/`, plus 7 unintegrated exit-0 author packets noted explicitly), compared against the 2026-11-16 checkpoint (`integration/coord/resumptions/20261116-checkpoint/CHECKPOINT.md`) and 2026-11-16 register (`claude-q/research/git_codex/lead_obligation_register/CRITICAL_PATH.md`).

**Legend**
- `PROVED`: unconditional Lean 4.35 theorem (standard 3 axioms only), integrated at `32ca0c1273` (or pre-2026-11-16).
- `CONDITIONAL`: proved reduction/adapter whose listed children remain open or obstructed.
- `OPEN`: unproved target; tagged with `LANE: <2026-11-18 task/lane names>` or **`NO LANE`**.
- `OBSTRUCTED`: frozen statement or required sub-interface formally refuted, proved unsatisfiable, or shown non-derivable; see `DEFECTS.md`.
- Edge tags: `[PROVED EDGE]` = compiled Lean implication; `[GAP EDGE]` = missing Lean bridge or unstated design link.
- Paths are relative to `/Users/zeng/Lean4D-worktrees/integration/` unless another worktree prefix is shown.

---

## 0. Terminal Endpoint (Sufficient Own-Realization Route)

The older universal endpoint `Poincare4D.ActualProductEndpointUniverse.poincare_of_actual_bare_proper_product` (requiring a product for *every* eligible open `U`) has an unresolved binding gap (`R13.BARE_BINDING`); it is **bypassed** by the proved sufficient own-realization route below (`R14.TERMINAL`), which reaches the exact original conclusion `∀ M, M ≃ₕ Sphere4 → Nonempty (M ≃ₜ Sphere4)`.

```text
R14.ORIGINAL — poincare_4d_topological [OPEN; NO LANE — final assembly + full build]
  [PROVED EDGE] R14.TERMINAL — Poincare4D.TopChainTerminal.terminal_of_ownProduct
      (research/git_claude/top_chain_terminal/source/OriginalRealizationTerminal.lean:32) [CONDITIONAL]
    [PROVED EDGE] R13.PRODUCT — Poincare4D.TopChainTerminal.OwnRealizationProduct
        (OriginalRealizationTerminalTarget.lean:50) [OPEN; NO LANE]
      [PROVED EDGE] R13.CONSUMER — Poincare4D.TopChainTerminal.ownProduct_of_blockCharts
          (OriginalRealizationTerminal.lean:51) [CONDITIONAL]
        [PROVED EDGE] R13.BLOCKS — Poincare4D.TopChainTerminal.OwnRealizationBlockCharts
            (OriginalRealizationTerminalTarget.lean:60) [OPEN; NO LANE]
          [PROVED EDGE] R16.H7.OWN — Poincare4D.Section10SkeletonR3.ownH7_to_H9R3 / ownH7_to_ownH8R3
              (research/git_codex/lead_section10_skeleton/source/Section10SkeletonR3.lean:74-77) [CONDITIONAL]
            [GAP EDGE] R16.H7 — Poincare4D.H2R5Port.H7TargetR3 / OwnH7TargetR3
                (research/git_claude/lead_h2_export_r5/source/H2R5PortTarget.lean:74-78) [OPEN; NO LANE]
              [PROVED EDGE] R16.H7.BRIDGE — Poincare4D.Section10H6.h6ToH7Target_holds
                  (research/git_claude/lead_h6_one_chunk/source/OneChunkReductions.lean) [CONDITIONAL]
                ├── [PROVED EDGE] R16.H6.CERTIFIED — CertifiedChunks (OneChunkTarget.lean:206) [OPEN; NO LANE]
                │     ├── [PROVED EDGE] R12.CANCEL — cancellationProductTarget_holds [PROVED (pre-11-16)]
                │     ├── [GAP EDGE] R16.H6.T2 — CertifiedChunks.cover / locallyFinite [OPEN; NO LANE]
                │     └── [GAP EDGE] R16.H6.E — oneChunkExchangeTarget (OneChunkTarget.lean:180) [OPEN; NO LANE]
                │           ├── [PROVED EDGE] R16.MIGRATION — live_h45_to_h6
                │           │     (research/git_codex/lead_h456_migration/source/H456Gate.lean:92) [CONDITIONAL]
                │           ├── [GAP EDGE] R16.H6.E1 — TopCertificate (TopChunkTarget.lean) [OPEN; NO LANE]
                │           ├── [GAP EDGE] R16.H6.E2 — CancellingPresentation [OPEN; NO LANE]
                │           ├── [GAP EDGE] R16.H6.N1 — crossing / crossing_only [OPEN; NO LANE]
                │           ├── [GAP EDGE] R16.H6.E3 — side_eq / side_chart_eq [OPEN; NO LANE]
                │           ├── [GAP EDGE] R16.H6.E4 — remaining belt-to-handle bridge [OPEN; NO LANE]
                │           ├── [GAP EDGE] R15.H1 — H1Target (expanded in §1) [OPEN]
                │           ├── [GAP EDGE] R15.H2 — H2TargetR21 (expanded in §2) [OPEN]
                │           ├── [GAP EDGE] R16.H3 — H3StatementR4 (expanded in §3) [OPEN]
                │           ├── [GAP EDGE] R16.H4 — H4StatementR4 (expanded in §4) [OPEN]
                │           └── [GAP EDGE] R16.H5 — H5StatementR4 (expanded in §5) [OPEN]
                └── [PROVED EDGE] R16.H6.ITINERARY — Itinerary (OneChunkTarget.lean:82) [OPEN; NO LANE]
                      └── [GAP EDGE] R16.H6.SEAMS — SharedSeams (OneChunkTarget.lean:41) [OPEN; NO LANE]
          [GAP EDGE] R13.UNIVERSAL — universal H1..H6 instantiation on own (U, R) [OPEN; NO LANE]
```

*(Note on `OwnRealizationProduct` vs `OriginalRealization`: `terminal_of_ownProduct` extracts ONE `R : OriginalRealization U` from `exists_original_countable_morse_decomposition`, and `exists_anchoredOriginalRealization` replaces `R` with an anchored `R'` on the **same** `U`, so an anchored-realization producer for H1–H7 suffices for `OwnRealizationBlockCharts` without proving `∀ R, stagesMeetFrontier R`; see DEFECT #3.)*

---

## 1. Subtree `R15.H1` — Improved Ends (`H1Target`)

```text
R15.H1 — Poincare4D.H1.H1Target
    (research/git_claude/lead_h1_exchanges/source/H1Target.lean:159) [OPEN]
  [PROVED EDGE] h1Target_of_leaves (H1NeatPiece.lean:55) & improveTargets_of_splitR21
      (research/git_claude/lead_h1_handle_leaf/source/H1HandleReduceR21.lean:119) [CONDITIONAL]
    ├── R15.H1.N — Poincare4D.H1.neatLevelTarget_holds [PROVED (pre-11-16)]
    ├── R15.H1.HANDLE — Poincare4D.H1.Handle.handleNeatTargetR2_holds [PROVED (pre-11-16)]
    ├── R15.H1.I1 — Poincare4D.H1.improveTarget_zero_holds [PROVED (pre-11-16)]
    ├── R15.H1.I2 — Poincare4D.H1.Handle.H1I2.i2GeometryW_holds / i2GeometryR2_holds
    │     (research/git_codex/lead_h1_unconditional_arc_i2/source/H1ArcI2Unconditional.lean:19-23)
    │     [PROVED 2026-11-18, commit 86c450a654! Closed by lanes H1-paths + H1-arc + H1-unconditional-arc-i2]
    ├── R15.H1.I3 — Poincare4D.H1.Handle.i3GeometryW (H1HandleTargetR2.lean:226)
    │     [OPEN; LANE: H1-I3a, H1-I3b-disk (obstructed as direct embeddable disk, DEFECT #4),
    │      H1-I3-admitted-collar-filling .. H1-I3-original-relative-normal-field,
    │      paused H1-I3-original-marked-ambient-extension]
    │     (Delivered through embedded smooth attaching circle + tip strips + relative normal field;
    │      missing: ambient field extension, embedded annulus, interior filling, frontier transversality, 2-handle site)
    ├── R15.H1.FRONTIER — Poincare4D.H1.Handle.stagesMeetFrontier (H1HandleTargetR21.lean:183)
    │     [OBSTRUCTED for arbitrary R (DEFECT #3: sideNonContainment_requires_topBelowFour);
    │      PROVED for anchored R' on same U: Poincare4D.H1.Handle.H1F.exists_anchoredOriginalRealization,
    │      lead_h1_frontier_anchored_realization/source/H1FAnchoredRealization.lean:136, commit 2a2c0683ea;
    │      LANE: H1-frontier-anchor — needs lead decision to adopt anchored R' in H1/H2/TopChain]
    ├── R15.H1.I4 — Poincare4D.H1.Handle.i4GeometryWR21 (H1HandleTargetR21.lean:177) [OPEN; NO LANE]
    └── R15.H1.I5 — Poincare4D.H1.Handle.i5GeometryW (H1HandleTargetR2.lean:228) [OPEN; NO LANE]
```

---

## 2. Subtree `R15.H2` — Middle-Level Blueprint & Relative 2/3 Morse (`H2TargetR21`)

```text
R15.H2 — Poincare4D.H2R5.H2TargetR21
    (research/git_claude/lead_h2_export_r5/source/H2R5TargetR21.lean:254) [OPEN]
  ├── [GAP EDGE] R15.H2.A1..A4, E1..E3 — BlueprintR21, SlabConventionR21, SmoothRealizationR5,
  │     ChunkTailProvenanceR21, slabFacesTargetR21, inTailTarget5R21 [OPEN; NO LANE]
  ├── [GAP EDGE] R15.H2.B1 — chunk Pi1Data from H1 [OPEN; NO LANE]
  ├── [GAP EDGE] R15.H2.B4 — chunkMorseProvenanceTargetR21 (H2R5TargetR21.lean:204) [OPEN; NO LANE]
  │     └── [GAP EDGE] R15.H2.B3A/B3B — PresentationBridge (RelativeMorse23 -> Relative23) [OPEN; NO LANE]
  │           └── [PROVED EDGE] R15.H2.B2 — Poincare4D.B2S.b2_of_leaves
  │               (research/git_codex/lead_h2_b2_spike/source/B2SReduce.lean:21) [CONDITIONAL]
  │               ├── R15.H2.B2.S1 — Poincare4D.B2S.B2S1 (B2SStatements.lean:17) [OPEN; NO LANE]
  │               ├── R15.H2.B2.S2 — Poincare4D.B2S.B2S2 (B2SStatements.lean:19) [OPEN; NO LANE]
  │               ├── R15.H2.B2.S3 — Poincare4D.B2S.B2S3 (B2SStatements.lean:65) [OPEN; NO LANE]
  │               ├── R15.H2.B2.S4 — Poincare4D.B2S.literal_b2s4 : B2S4
  │               │     (lead_h2_literal_birth/source/B2SLiteralLocalBirth.lean:128)
  │               │     [PROVED 2026-11-18, commit 77c9981e2e! LANE: H2-B2S4-literal-birth]
  │               ├── R15.H2.B2.S5 — Poincare4D.B2S.b2s5_holds : B2S5
  │               │     (lead_h2_b2s5_literal_assembly/source/B2S5LiteralAssembly.lean:13)
  │               │     [PROVED 2026-11-18, commit 05b65c45f0! LANE: H2-B2S5-* (17 tasks)]
  │               ├── R15.H2.B2.S6 — Poincare4D.B2S.B2S6 (B2SStatements.lean:71)
  │               │     [OPEN; LANE: H2-B2S6-original-* (8 tasks — native birth state, attaching circle,
  │               │      regular cylinder, conditional nonlocal flow strip; trade & iteration open)]
  │               ├── R15.H2.B2.S7 — Poincare4D.B2S.B2S7 (B2SStatements.lean:57)
  │               │     [OBSTRUCTED AS STATED (DEFECT #5: not_b2s7_of_protected_crossing &
  │               │      expandedCollarCounterexample_holds, commit 167b2b150c);
  │               │      LANE: H2-B2S7-protected-collar-critical-obstruction + H2-B2S7-original-* (29 scopes:
  │               │      cancellation state & survivor localization proved modulo 3 clearance hypotheses)]
  │               └── R15.H2.B2.S8 — Poincare4D.B2S.B2S8 (B2SStatements.lean:88)
  │                     [OPEN; LANE: H2-B2S8-original-dual-collar / morse-reversal / return-state
  │                      (B2S8Reverse PROVED; B2S8Eliminate conditional transport open)]
  ├── [GAP EDGE] R15.H2.C1..C3 — classToTailTargetR21, C2.GEOMETRY (handle slides) [OPEN; NO LANE]
  │     ├── R15.H2.C2.COLUMN — columnReductionTarget_holds [PROVED (pre-11-16)]
  │     └── R15.H2.C2.KERNEL — kernelBasisTarget_holds [PROVED (pre-11-16)]
  ├── [GAP EDGE] R15.H2.D1..D2 — chunk excision & tail-index agreement [OPEN; NO LANE]
  ├── [GAP EDGE] R15.H2.MIDDLE — middleLevelRegularTarget (H2R5TargetR21.lean:242) [OPEN; NO LANE]
  └── [GAP EDGE] R15.H2.JOINT — JointExportR4 (FlowExportR3, initialEmpty, IncidenceSupportR4,
        PairCompatibilityR4, orbitSamples, compare3, identified) [OPEN; NO LANE]
```

---

## 3. Subtree `R16.H3` — Middle-Level Casson/Whitney Towers (`H3StatementR4`)

```text
R16.H3 — Poincare4D.H3.H3StatementR4
    (research/git_claude/lead_h3_design/source/H3AssemblyR4.lean:103) [OPEN]
  [PROVED EDGE] h3StatementR4_of_subtargets (H3AssemblyR4.lean:103) [CONDITIONAL]
    ├── [PROVED EDGE] R16.H3.A — H3aTargetR4 [OPEN]
    │     ├── R16.H3.A0/A1 — OrientedSheets, SlabLevelsR2 [OPEN; NO LANE]
    │     ├── R16.H3.A2..A5 — BSystemR2 (casson, cover, signs) & SheetAttachment (H3Target.lean:87-146)
    │     │     [OPEN; LANE: Whitney-H3-original-* (20 scopes: bSystemSheetPair_holds, 4-patch immersed lens,
    │     │      finite self-pairs, triple exclusion, conditional mixed transversality, opposite seam signs;
    │     │      full-sphere smooth admission, zero framing/winding, embedded disk / tower implantation open)]
    │     ├── R16.H3.TSHRINK — tower-shrinking / disjointness in N¹ [OPEN; NO LANE]
    │     ├── R16.H3.A6..A8 — KSystem (KIsSurgery/KFlow/XFlow/DirectFlowR3), XCertificateR2, A/D_negligible [OPEN; NO LANE]
    │     └── R16.H3.A10..A11 — CleanAttachment, XDisjointR3, MinusThreads, PushedCollar [OPEN; NO LANE]
    ├── [PROVED EDGE] R16.H3.B — h3b_of_jointR4 (H3AssemblyR4.lean:95) [CONDITIONAL on R15.H2.JOINT; NO LANE]
    ├── [PROVED EDGE] R16.H3.C — H3cTargetR4 (PostPassConfiguration) [OPEN; NO LANE]
    └── [PROVED EDGE] R16.H3.D — H3dTargetR4 (PostPassTowers, RequestFamily, ThreadingRequestR3) [OPEN; NO LANE]
```

---

## 4. Subtree `R16.H4` — Reembedding (Row 8) & Infinite Casson Standardness (Row 10)

```text
R16.H4 — Poincare4D.H456.H4StatementR4
    (research/git_codex/lead_h456_migration/source/H456H4H5.lean) [OPEN]
  ├── R16.H4.T0 — PlacementInput.geometry / SixStageGeometry [OPEN; NO LANE]
  ├── R16.H4.T1 / R08.T51 — Poincare4D.PlacementContractR3.sourceTheorem51TargetR3
  │     (research/git_codex/lead_placement_contract_r3/source/ControlledSBPlacementTargetR3.lean:27) [OPEN]
  │     ├── R08.7.SMOOTH — Poincare4D.PlacementContractR3.SBDefiningData
  │     │     (lead_casson_actual_sb_defining_data/source/ActualSBDefiningData.lean:21,100)
  │     │     [PROVED 2026-11-18, commit 376ff726a2! LANE: Casson-actual-whole-child-strict-nesting + SBDefiningData]
  │     ├── R08.7.RETAINED — Poincare4D.PlacementContractR3.RetainedGeometry (PlacementGeometryR3.lean:95)
  │     │     [OBSTRUCTED / OVER-CONSTRAINED (DEFECT #7): off-limit smooth atlas PROVED
  │     │      (lead_casson_actual_off_limit_smooth_atlas, b2497e89fa), but unconsumed field `regular_eq`
  │     │      triggered 36k-line Whitehead/Loop/Moise detour; LANES: Casson-actual-explicit-seam-atlas ..
  │     │      off_limit_smooth_atlas (ESSENTIAL), frontier_charts/unary_end/Whitehead/Loop/Moise/antichain (DETOUR)]
  │     ├── R08.8.ITERATION — controlledIteration_to_SourcePlacement [OPEN — NOT STATED IN LEAN; NO LANE]
  │     ├── R08.6 — boundary-fixed engulfing & controlled iteration [OPEN — NOT STATED IN LEAN;
  │     │     LANE: Casson-actual-upper-branch-geometric-core .. first-successor-spine-cofibration + remaining-chart-joins]
  │     ├── R08.5 — Mitosis / truncation [OPEN — NOT STATED IN LEAN;
  │     │     LANE: Casson-actual-corrected-frontier-nullity, mitosis_upper_components, relative-upper-six-nullity]
  │     └── R08.4.ALL — Poincare4D.Row4Design.row4_of_leaves
  │           (research/git_claude/lead_row4_design/source/R4DAssembly.lean:380) [CONDITIONAL]
  │           ├── R08.2.SMOOTH — Poincare4D.SmoothStage.smoothStageTarget
  │           │     (lead_a2_nov18_smooth_stage/source/Nov18SmoothStageClosed.lean:30)
  │           │     [PROVED 2026-11-18, commit d358bad36d! LANE: A2-core]
  │           ├── R08.GP.GLOBAL — Poincare4D.GPL.Global.globalDiskTransversality_holds
  │           │     (lead_gpl_native_joint_finite_isotopy/source/GPLGlobalResult.lean:36)
  │           │     [PROVED 2026-11-18! LANE: GPL-native-common-chart-capture .. joint-finite-isotopy]
  │           ├── R08.3.DUAL — Poincare4D.Row4Design.a9Target (R4DStatements.lean:89)
  │           │     [OBSTRUCTED on two-sided normal-tube route (DEFECT #6: row3NormalTube_isEmpty, f7a65d381b);
  │           │      OPEN on one-sided route; LANE: GPL-native-original-compact-window-supply +
  │           │      GPL-native-original-compression-* + unintegrated one-sided-row3-rounding]
  │           ├── R08.4.MOVES — lemma31MovesTarget (R4DStatements.lean:134) [OPEN; NO LANE]
  │           ├── R08.4.NEGL — geometricDualNegligibleTarget (R4DStatements.lean:141) [OPEN; NO LANE]
  │           ├── R08.4.NBHD — towerNeighbourhoodTarget (R4DStatements.lean:187) [OPEN; NO LANE]
  │           ├── R08.4.SUB — Poincare4D.Row4Design.subTowerTarget (R4DStatements.lean:224)
  │           │     [OBSTRUCTED — FORMALLY REFUTED (DEFECT #1: Poincare4D.B7A.not_subTowerTarget, bcfe0b298d);
  │           │      LANE: B7a-* (refutation DONE), B7-topological-subtower (replacement)]
  │           ├── R08.4.GRAFT — Poincare4D.Row4Design.graftTarget (R4DStatements.lean:236)
  │           │     [OBSTRUCTED — PROVED EMPTY AT DEPTH-0 SEAM (DEFECT #2: Row4Design.not_nonempty_graft_of_root_seam,
  │           │      f811bcf258); LANE: B7b-* + B7-Theorem42-actual-topological-placement (topological replacement DONE);
  │           │      B7-actual-* smooth rim-splice lane BLOCKED BY DESIGN (DEFECT #8b: B7ParentTieConsumer.lean:51)]
  │           ├── R08.4.GRAFTPI1 — Poincare4D.Row4Design.graftPi1Target (R4DStatements.lean:243)
  │           │     [OPEN; blocked on B7a/B7b refreeze + factor-by-factor strategy REFUTED (DEFECT #8a:
  │           │      B7ArbitraryRootMeridian.lean:150); LANE: B7-roof-* + B7-actual-restricted-roof-* + B7-actual-*-meridian]
  │           ├── R08.4.RESTRICT — restrictTowerTarget (R4DStatements.lean:261) [OPEN; NO LANE]
  │           ├── R08.4.SHADOW — embeddedShadowStrong (R4DStatements.lean:265) [OPEN; NO LANE]
  │           ├── R08.4.COLLAR — collarCorrectionTarget (R4DStatements.lean:271) [OPEN; NO LANE]
  │           ├── R08.4.CHAIN — collarChainStepTarget (R4DStatements.lean:343) [OPEN; NO LANE]
  │           ├── R08.4.TRIANGULAR — triangularStageTarget (R4DStatements.lean:378) [OPEN; NO LANE]
  │           ├── R08.4.FIVE — addendumFiveTarget (R4DStatements.lean:384) [OPEN; NO LANE]
  │           └── R08.4.SEVEN — addendumSevenTarget (R4DStatements.lean:391) [OPEN; NO LANE]
  ├── R16.H4.T2RAW — RawStageComparison / rawCassonComparisonTarget (RawComparisonTargetR3.lean:13,21) [OPEN; NO LANE]
  ├── R16.H4.T2LIFT — collarLiftTarget / admissibleCollarTarget (ControlledSBPlacementTargetR3.lean:50,63) [OPEN; NO LANE]
  ├── R16.H4.T3 — RelativeOpenStandard / Row 10 Infinite Casson Standardness [OPEN]
  │     [PROVED EDGE] R10.COMMON — CollarEndpoint.ofCommonQuotient [CONDITIONAL]
  │     ├── R10.A.RECOGNITION — actualAlphaRecognition_holds [PROVED (pre-11-16)]
  │     ├── R10.I.DISKS — idealDiskFamily_holds [PROVED (pre-11-16)]
  │     ├── R10.J.MEETING — jointAssociationMeetingProducerTarget (JointMeetingTarget.lean:113)
  │     │     [OPEN + R2/R3 MISMATCH (DEFECT #9: imports PlacementContractR2.SourcePlacement); NO LANE]
  │     ├── R10.J.ASSOC — geometricAssociationProducerTarget (JointAssociationTarget.lean:115) [OPEN; NO LANE]
  │     ├── R10.B11 — actualBetaToCommonQuotientTarget (ActualBetaCommonQuotientTarget.lean:36) [OPEN; NO LANE]
  │     │     ├── R10.B2 — actualBetaDesignIdentificationTarget (ActualBetaCommonQuotientTarget.lean:17)
  │     │     │     [OPEN + R1/R3 MISMATCH (DEFECT #9: imports PlacementContract.SBDefiningData); NO LANE]
  │     │     ├── R10.B9 — actualBetaRecognitionFromControl_holds [CONDITIONAL]
  │     │     │     ├── R10.B8 — betaSphereControlTarget (ActualBetaRecognitionTarget.lean:39) [OPEN; NO LANE]
  │     │     │     ├── R10.B4.PROPER/BOUNDARY — BetaInteriorGeometry (BetaIntFieldsTarget.lean:13) [OPEN; NO LANE]
  │     │     │     └── R10.B4 — betaCollarSeparationTarget (ActualBetaRecognitionTarget.lean:17) [OPEN; NO LANE]
  │     │     └── R10.COLLAR — FullCollarNormalizationTargetR3 [OPEN; NO LANE]
  │     └── (Note: lead_casson_actual_root_rim_obstruction proved fixed-rim shrinking impossible on raw regions — DEFECT #7a)
  └── R16.H4.R0/R1 — SameTrackTube, TowerTube (H45Target.lean:83) [OPEN; NO LANE]
```

---

## 5. Subtree `R16.H5` — Embedded Whitney Moves & DET (`H5StatementR4`)

```text
R16.H5 — Poincare4D.H456.H5StatementR4
    (research/git_codex/lead_h456_migration/source/H456H4H5.lean) [OPEN; NO LANE]
  ├── R11.DET — Disk Embedding Theorem / embedded framed Whitney disk [OPEN — NOT STATED IN LEAN;
  │     only partial immersed lens & seam signs in Whitney-H3; framing/embedding/DET have NO LANE]
  ├── R16.H5.ACTION — OneMoveActionR4 (W0..W4, RemovesPair, XSide.local_supports) [OPEN; NO LANE]
  ├── R16.H5.BELTS — FinalBeltDataR4 [OPEN; NO LANE]
  ├── R16.H5.PAIR — FinalPairingR4 [OPEN; NO LANE]
  └── R16.H5.W5 — H5BTarget / H5XTarget (H45Target.lean:271-274) [OPEN; NO LANE]
```

---

## 6. Executive Bottom Line on the Frontier (2026-11-21)

1. **Major unconditional closures since 2026-11-16 (5 genuine critical-path milestones):**
   - `R08.2.SMOOTH` (`smoothStageTarget_holds_nov18`, `d358bad36d`)
   - `R15.H1.I2` (`arcSiteLeaf_holds`, `i2GeometryW_holds`, `i2GeometryR2_holds`, `86c450a654` — *already closed before R16 Wave 1!*)
   - `R15.H2.B2.S4` (`literal_b2s4`, `77c9981e2e`) and `R15.H2.B2.S5` (`b2s5_holds`, `05b65c45f0`)
   - `R08.GP.GLOBAL` (`globalDiskTransversality_holds`) and `R08.7.SMOOTH` (`actualSBDefiningData`, `376ff726a2`)
   - Plus `R15.H1.FRONTIER` resolved on an anchored realization `R'` on the same `U` (`exists_anchoredOriginalRealization`, `2a2c0683ea`).
2. **Severe structural imbalance in the 2026-11-18 continuation:** ~72,000+ Lean lines (~35% of the entire continuation) went into **refuted B7 replacement designs** (~36.4k L) and an **unconsumed Casson `RetainedGeometry.regular_eq` / Whitehead / Loop / Moise detour** (~36k L + 514 rebuilt Moise modules), while **over 60% of the critical-path subtrees (`H1 I4/I5`, `H2 B2S1–S3/B3/C1–E3/Joint`, `H3` non-Whitney, `H4`, `H5`, `H6`, `Row 8 B4–B10`, `Row 10 Beta`) had NO LANE at all.**
