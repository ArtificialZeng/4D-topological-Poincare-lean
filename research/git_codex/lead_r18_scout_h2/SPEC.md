# LEAD-R18-SCOUT-H2: Open H2 Rows on Layout R2 (`SPEC.md`)

Scope: open rows of H2 (`WAVE_R31.md`, `H2FStatementsR31.lean`) on layout R2 (`jointLayoutR2 O B X`, `jointSlabsR2 O B X`, `jointPushR2 O B X` in `H2NA2R2.lean`, namespace `Poincare4D.H2N`), excluding B1. Already PROVED on R2: E1 selection, E1 consecutive, A1, A2a, A2b/A2 (`a2_on_jointR2`), A3 (`a3_on_jointR2`, `H2NA3R2.lean`), A2d (`frame_inTailR3`, conditional), E3 assembly (`h2Target_of_leaves_R31`, conditional). All `Poincare4D.H2F.*` unless noted.

## 1. Open H2 Rows (Excluding B1)

| Row | Exact Lean statement (constant, module file) | Inputs | Input NOW on R2? | Status notes |
|---|---|---|---|---|
| Whole-Z orient. | `ZOrientationR3 L` (`H2FStatementsR3.lean:69`) = `∀ i, ZFaceSideOrientationR3 w i (L.Z i)` | `w`, `L.Z` (`zTriadOf (designedFitR2 O) i`) | **yes** (indep. of `B, X`) | OPEN; unattacked on R2; passed unchanged to H67 (`frame_Z_orientation_R3`). |
| Labels | `LabelsAdmissible labels` (`H2FDiagramR3.lean:18`) | `labels : Diagram106Labels` | **needs the labels from the lead** | OPEN for printed p. 444 (`LABELS_NEEDED.md`); synthetic witness proved; empty-list hunt refuted (`not_old_degenerateLabels_admissible_R3`). |
| A2c / E2 | `E2IncidenceR3 F.diagram` (`H2FDiagramR3.lean:62`) | `S`, `labels`, `L.Z`, `L.B (i+1).lower`, `LegacySlabsR3 S labels` | **needs the labels from the lead** (+ `B.lower` from **B and X cores**) | OPEN; only 0-footprint model proved (`e2_footprint0_carved_model_R3`). |
| B2 | `∀ i, B2Target (F.Yrounded i) (F.Ystate i)` & `B2Target (F.Qrounded i) (F.Qstate i)` (`H2FStatements.lean:82`); producer `Poincare4D.B2S.StandaloneR3b.B2R3b` (`B2CStatementsR3b.lean:141`) | `AdmissibleInputR3` (NOW from `a3_on_jointR2`) + `Pi1Data (L.Yplus/Qplus i)` | **yes** for B2S1/B2S2; **needs B1** for B2S3/B2S6/B2S8/full `B2R3b` | 3 PROVED (B2S4/S5/S7), 5 OPEN (B2S1/S2/S3/S6/S8). Universal seed/0-1/reversed suppliers **REFUTED** on bare `AdmissibleInputR3` (see §3). |
| B3a | `∀ i, B3aTargetR31 (F.Ynative i)` & `B3aTargetR31 (F.Qnative i)` (`H2FStatementsR31.lean:49`) | `Ystate`/`Qstate` (`B2Target`), `ChosenB3PresentationR31` | **needs B2** (benchmark NOW) | OPEN; reduced by `b3aTargetR31_iff` to `NativeCutOnlyFootSupplyR31` (reduced to `NativeCutTileGeometryR31` + `NativeCutBarrierPlacementR31`) & `ChosenAfterMarksSupplyR31`. `sidedChosenR31` VACUOUS on cuts. |
| B3b | `∀ i, B3bTargetR31 (F.Ynative i)` & `B3bTargetR31 (F.Qnative i)` (`H2FStatementsR31.lean:54`) | `ChosenB3PresentationR31` | **needs B2** (benchmark NOW) | Readout PROVED (`b3bTargetR31_holds`); positive producer `ChosenB3PresentationSupplyR31` OPEN. Universal R3 B3b **FALSE** (`universal_B3b_iff_empty_R3`); old R1 B3b **FALSE** (`not_old_b3b_of_critical`); rescaled core excluded (`rescaled_core_excluded_R31`). |
| C1 | `C1Target w F.basis` (`H2FStatements.lean:108`) | `O`, `w = canonicalWindows O`, `F.basis : ∀ i, CarriedBasis w i` | **yes** | Lift PROVED on `c1WindowsR31 O` (`c1Target_on_chosen_windows_R31`), OPEN on `canonicalWindows O` (needs `C1FixedShellSurjectiveSupplyR3`). Basis existence OPEN, reduced to `C1CompactKernelSupplyR3 O`. |
| C2 | `∀ i, C2Target (F.B i)` (`H2FStatements.lean:117`) | `L.Yplus i`, `L.B i`, `(F.Ynative i).core.canonical`, `SlidBody` | **needs B2** (via B3 `Ynative`) | Algebra PROVED (`kernelBasisTarget_holds`, `columnReductionTarget_holds`, `kernelChange_exists`, `c2_boundary_zero`). Slides, subbody `B`, `Pi1Iso B.lower/upper` OPEN. |
| C1/C2 rank | `∀ i, (F.basis i).rank = (F.B i).core.canonical.triad.filtration.three` (`H2FStatementsR31.lean:110`) | `F.basis` (C1), `F.B` (C2) | **needs the B and X cores** (+ C1) | OPEN; unattacked. |
| D1 | `∀ i, D1TargetR2 (L.Z i) (F.X i)` (`H2FStatementsR2.lean:84`) | `L.Z`, `L.B`, `L.X`, `F.B` (C2), `(F.Qnative i).core` (B3 Q) | **needs B2** & **needs the B and X cores** | OPEN; unattacked on actual slabs. |
| D2 | `∀ i, D2Target (F.X i)` (`H2FStatements.lean:154`) | `F.X` (D1 output) | **needs the B and X cores** | OPEN; dual trivial attaching disks & `Pi1Iso X.lower/upper` unattacked. |
| E1 between | `∀ i, E1Between w i (F.B i).core (F.X i).core` (`H2FStatements.lean:160`) | `w`, `(F.B i).core`, `(F.X i).core` | **needs the B and X cores** | OPEN; carrier containment in `tail (w.low i) \ interior (tail (w.high i))`. |
| A4 | `∀ i, A4Target (F.B i).core (F.X i).core` (`H2FStatements.lean:167`) | `(F.B i).core`, `(F.X i).core` | **needs the B and X cores** | OPEN (`SmoothRealizationR5` on both final cores). |
| B4 | `∀ i, B4Target (F.B i).core (F.X i).core` (`H2FStatements.lean:172`) | `(F.B i).core`, `(F.X i).core` | **needs the B and X cores** | OPEN (`ChunkMorse` on final cores); readout `frame_morseProvenanceR31` PROVED. |
| C3 | `C3TargetR2 B` (`H2FStatementsR2.lean:96`) = `classToTailTargetR21 B` | `B := blueprintR31 F h` | **needs the B and X cores** (full frame) | OPEN; literal case `classToTailTargetR21_of_literal` PROVED; enlarged-pair case OPEN. |
| A2e | `slabFacesTargetR21 B` (`H2R5TargetR21`, `WAVE_R31.md:31`) | `B`, E2 slabs | **needs the labels from the lead** & **B and X cores** | OPEN; outside `H2TargetR21` root (needed for H3). |
| E3 (inhabit) | `H2LeavesR31 seed labels windows layouts slabs pushes` (`H2FFrameR31.lean:145`) | all frame checks + C3 | **needs B1 + B2 + B/X cores + labels** | Assembly `h2Target_of_leaves_R31` PROVED; inhabitance OPEN. *(H3-facing `MIDDLE/FLOW/SUPPORT/PAIRS/ORBITS/IDENT/COMPARE/JOINT` sit outside `H2TargetR21`; R2 `COMPARE` obstructed at nonzero handles by `H345CompareR2.joint_compare_has_no_handles`.)* |

## 2. Rows That Can Start NOW Independently of B1

1. **Whole-Z orientation on R2** — Target: `∀ O B X, ZOrientationR3 (jointLayoutR2 O B X)`, i.e. `∀ i, ZFaceSideOrientationR3 (canonicalWindows O) i (zTriadOf (designedFitR2 O) i)` (does not depend on `B, X`).
   - Accepted modules: `H2NA2R2`, `H2NLayoutOf`, `H2NDisjointBands`, `H2FStatementsR3`, `H2KJointLayout`.
   - Math: `zTriadOf (designedFitR2 O) i` is `disjointTriadUnion` of pushed raw chunk `markImage (rawMotionAt O i) (zRawMarking O i)` and the 4 short slabs `allSlabMarksOf (designedFitR2 O) i`. Prove physical face traces (`lower/upper ∩ cylinderBoundary = carrier ∩ lowerEnd/upperEnd`), side-chart endpoint images (`t = 0, 1`), and parity-signed `physicalHeightR3` monotonicity (`w.first i % 2 = 1` reverses direction) summand-by-summand.
2. **C1 basis production & R2 shell-lift check** — Targets: (i) `C1CompactKernelSupplyR3 O` (`H2FC1BasisSupplyR3.lean:64`) giving `∀ i, CarriedBasis (canonicalWindows O) i` via `c1_tail_basis_of_compact_kernel_R3 O`; (ii) `C1FixedShellSurjectiveSupplyR3 (canonicalWindows O)` (`H2FC1FixedShellR3.lean:19`) or `C1WindowClearanceSupplyR31 (canonicalWindows O)` (`H2FC1UniformR31.lean:59`) — unless lead rebases R2 onto `c1WindowsR31 O` where `c1Target_on_chosen_windows_R31` already proves `C1Target`.
   - Accepted modules: `H2FC1UniformR31`, `H2FC1BasisSupplyR3`, `H2FC1FixedShellR3`, `H2FC1TripleR3`, `H2NA2R2`.
   - Math: `c1_tail_H3_equiv_compact_H2_R3` identifies tail `H₃(tail n, tailLower n)` with compact-side `H₂(compactSide (tail n), minusSide n)`. Realizing that compact `H₂` as `ker A.mulVecLin` for a finite integer matrix `A` builds the `ℤ`-basis; verifying `c1ShellThresholdR31 O (w.first i) ≤ w.middle i` (or adopting `c1WindowsR31 O`) closes `C1Target`.
3. **B2 leaves B2S1 & B2S2 on R2 (no `Pi1Data` needed)** — Targets (on `A : JointMarkSupply (jointLayoutR2 O B X)` from `a3_on_jointR2 O B X` / `jointMarkSupplyR2OfChambers`, with `AY i := MarkedCollarSupply.r3bInput (A.Y i)`, `AQ i := MarkedCollarSupply.r3bInput (A.Q i)`):
   - **B2S1**: `∀ i, B2S1R3b (AY i) ∧ B2S1R3b (AQ i)` via `exists_banded_state_of_physical_seed_height` (`B2CBandedPhysicalSeedHeight`) or `b2s1R3b_of_banded_seed_height` (`B2CBandedSeedHeightR3b` once R2 physical-end marking holds).
   - **B2S2**: `∀ i, B2S2R3b (AY i) ∧ B2S2R3b (AQ i)` via `b2s2R3b_of_end_germ_and_core_orbits` supplying `B2CPhysicalEndGermSupplyR3b` (on R2's concrete `Yplus i`/`Qplus i` collars) and `B2CIntrinsicNoCoreOrbitSupplyR3b`.
   - Accepted modules: `H2NA3R2`, `H2NA2R2`, `B2CStatementsR3b`, `B2CBandedPhysicalSeedHeight`, `B2CPhysicalEndGermR3b`, `B2CIntrinsicChartOrbitsR3b`, `B2CJointPhysicalOrderingR3b`.
   - Math: Neither `B2S1R3b` nor `B2S2R3b` consumes `Pi1Data`. B2S1 perturbs the smooth reference height inside the R2 middle band to a finite nondegenerate relative Morse height; B2S2 checks that R2 marks `Ends ∩ carrier ⊆ D.N` with zero exterior normal speed and separates two inverted Morse cores by a carrier-local Sard perturbation.
4. **B3a/B3b positive benchmark & R5.1 attachment geometry (independent of B1/B2)** — Targets: `SidedOrderedChosenSupplyR31` (`H2FOrderedBenchmarkR31.lean:47`, i.e. `ChosenB3PresentationSupplyR31 sidedOrderedStateR31`), plus general `NativeCutTileGeometryR31`, `NativeCutBarrierPlacementR31` (`H2FNativeTileFirstIntegralR31.lean:110`), `SidedAfterSupplyR3` (`H2FB3AfterR3.lean:43`).
   - Accepted modules: `H2FStatementsR31`, `H2FFrameR31`, `H2FOrderedBenchmarkR31`, `H2FNativeTileFirstIntegralR31`, `H2FB3AfterR3`.
   - Math: Extend the compiled local quadratic tiles (`sided_ordered_local_tiles_R31`) with a global `NativeProductCollarR2` regular complement and construct positive-handle sided R5.1 `CanonicalPresentationR5` after-stages (`SidedAfterMarksR3`) carrying literal opening height equality. Solves the shared B3a/B3b bottleneck before B2 closes.

## 3. B2 Leaves (`Poincare4D.B2S.StandaloneR3b`, `r3b_reviewed/source/B2CStatementsR3b.lean`)

Assembly: `b2R3b_of_leaves` (8 leaves; `B2CStatementsR3b.lean:144`). Stronger reductions: `b2R3b_of_remaining_supplies` (`B2CRemainingSuppliesR3b.lean:25`), `b2R3b_of_local_geometric_supplies` (`B2CJointRemainingSuppliesR3b.lean:32`).
*(Note: `WAVE_R31.md:20` cites older continuation-5 names: `B2CProductCrossingSectionsR3b` is now **PROVED** by `exists_product_crossing_sectionsR3b`; `B2CA3OrderingExtensionR3b` and `B2CZeroOneCrossingSupplyR3b` are superseded in continuations 6–8.)*

| Leaf | Exact type (`B2CStatementsR3b.lean`) | Status | Needs `Pi1Data` (B1)? | Remaining supplier / obstruction (`r3b_reviewed/`) |
|---|---|---|---|---|
| **B2S1** | `B2S1R3b A := Nonempty (AdmissibleState A)` (L106) | **OPEN** (product proved: `product_b2s1R3b_witness`) | **NO** | `B2CBandedSeedHeightR3b` **REFUTED** on bare `AdmissibleInputR3` (`HalfBirth.exists_seed_without_interior_working_support`, `B2CSeedSupportAtPhysicalEnd.lean:166`). Open relaxed supplier: `B2CBandedPhysicalSeedHeight A` (`B2CBandedPhysicalSeedHeight.lean:29`). |
| **B2S2** | `B2S2R3b A` (L108: reorder to `Ordered`) | **OPEN** (product proved: `product_b2s2R3b_holds`) | **NO** | Reduced to `B2CPhysicalEndGermSupplyR3b A` (not implied by bare `AdmissibleInputR3`, `HalfBirth.admissible_does_not_mark_physical_end`) + `B2CIntrinsicNoCoreOrbitSupplyR3b A` (`B2CJointPhysicalOrderingR3b.lean:19`). |
| **B2S3** | `B2S3R3b A := B2S7R3b A → Pi1Data Z → ...` (L117: 0-elim) | **OPEN** (0/1 product exercise proved) | **YES** | `B2CPreparedZeroOneCrossingSupplyR3b` & `B2CSeparatedZeroOneIsolationSupplyR3b` **REFUTED** on bare `AdmissibleInputR3` by (i) noncompact exterior bands (`ExteriorModel.exterior_model_no_prepared_zero_oneR3b`, `exterior_model_no_separated_zero_oneR3b`) and (ii) unmarked physical ends (`HalfBirth.not_prepared_zero_one_supply`, `HalfBirth.not_supported_zero_one_isolation`, `exists_signed_count_obstruction`). |
| **B2S4** | `B2S4R3b := B2S4` (L124: local birth) | **PROVED** (`literal_b2s4`, non-vacuous) | NO | Discharged. |
| **B2S5** | `B2S5R3b := B2S5` (L125: disk/ambient isotopy) | **PROVED** (`b2s5_holds`, non-vacuous) | NO | Discharged. |
| **B2S6** | `B2S6R3b A := B2S4R3b → B2S5R3b → B2S7R3b A → Pi1Data Z → ...` (L127: 1→3 trade) | **OPEN** | **YES** | Reduced to `B2CTradeCrossingSupplyR3b A` (`B2CTradeCrossingR3b.lean:41`, takes `Pi1Data Z`) / `B2COrderedBandedTradeSupplyR3b A`. Open: turn `Pi1Data` homotopy into cleared strip, protected `DiskInput` for B2S5, and exact `OneCrossing`. |
| **B2S7** | `B2S7R3b A` (L112: active-band cancellation) | **PROVED** (`b2s7R3b_holds`, non-vacuous) | NO | Discharged; `exists_product_crossing_sectionsR3b` (`B2CProductCancellationR3b.lean:65`) proved. |
| **B2S8** | `B2S8R3b A` (L133: 4/5-elim by reversal, takes `Pi1Data Z`) | **OPEN** (4/5 product exercise proved) | **YES** | Reduced to `B2CReversedLowSuppliesR3b A` (`B2CReversedLowR3b.lean:23`, reversed B2S3+B2S6), **REFUTED** on bare `AdmissibleInputR3` (`HalfBirth.reversed_unpaired_minimum_obstructs_low_supplies`, `B2CReversedUnpairedMinimum.lean:17`). |

**Summary of open B2 leaves not needing `Pi1Data`**: exactly **2 of 5** — **`B2S1R3b`** and **`B2S2R3b`**. (`B2S3R3b`, `B2S6R3b`, `B2S8R3b` all require `Pi1Data Z`.)

## 4. Verbatim Lead Decisions Requested by the Documents

*(Note: `H2CharacteristicHeightNorm` does **not** appear anywhere in the named read directories `lead_h2_frame_r16/`, `lead_h2_b2_chain_r16/`, `lead_r17_h2_fit/`, or `lead_r18_h2_a3_n/`. The height-normalization decisions found in these files are quoted below.)*

1. **C1 windows (`c1WindowsR31` vs `canonicalWindows`)** — `lead_h2_frame_r16/leaves2/HANDOFF.md:133-137`:
   > "Select whether to use the compiled `c1WindowsR31` in the joint layout or verify the earlier width. The pending B3 work is the positive chosen presentation, including the full native regular complement of the local tiles and the R5.1 after-stage with the literal marks. Neither requires a second choice of a normalized core."
2. **Diagram 10.6 labels (printed p. 444)** — `lead_h2_frame_r16/LABELS_NEEDED.md:3-12` (see also `lead_h2_frame_r16/HANDOFF.md:215-217`, `CHANGES_R3.md:20`):
   > "Please transcribe these data from the printed figure and its seven-fold arrows. 1. The active arrow slots among the three numbered Spec 5 families, for chunk zero and for a generic positive chunk. 2. Each active arrow's ordered source and target vertex bars, with predecessor/successor subscripts and the marked face regions the bars span. 3. The ordered footprint bars of S¹ through S⁶ at zero and at a positive chunk. Mark omitted slots explicitly. 4. The three away slots and their collar intervals [0,1], [1,2], or [0,2]. Keep S³ identified as the exceptional closed-difference slab. 5. For each non-away slab except S³, the active parent arrow key and the ordered inherited source/target bars. Both inherited bars must be nonempty. 6. Which inherited portions of the seven stages lie in each parent stage and which final portion is the slab's physical footprint. The frame reads these through the parameter `Diagram106Labels`."
3. **B2 physical-end exclusion (for B2S1/B2S3/B2S8 obstructions)** — `lead_h2_b2_chain_r16/r3b_reviewed/local/HANDOFF.md:11`:
   > "The lead can exclude physical ends from `interior Z.carrier \ closure D.N` or allow a supported physical-end move. The incidence condition excludes this example without requiring an ambient compact band."
4. **B2 ambient vs carrier-local 0/1 cancellation route** — `lead_h2_b2_chain_r16/r3b_reviewed/HANDOFF.md:36-38`:
   > "For the actual slab the next choice is a carrier-local cancellation strip or a named A3 extension that makes the selected ambient band compact and excludes exterior critical points."
5. **Adopt R2 layout & R18 A3 closure** — `lead_r17_h2_fit/t4/HANDOFF.md:83` & `lead_r18_h2_a3_n/HANDOFF.md:60`:
   > "Adopt layout revision R2 (`designedFitR2`, `jointLayoutR2`, `jointSlabsR2`, `jointPushR2`): T1–T3 and `a2_on_jointR2` are officially built (exit 0), independently audited, non-vacuous at index 0, and recover the R1 layout by `rfl`."
   > "accept and adopt the 5 modules of `lead_r18_h2_a3_n` (`H2NFlowHelpersR2`, `H2NChamberFlowStayR2`, `H2NChamberBandsR2`, `H2NChamberSideCollarR2`, `H2NA3R2`), closing leaf A3 on the canonical layout R2."
6. **Residual design choices (`DESIGN_QUESTIONS.md` & `leaves/HANDOFF.md`)**:
   - B3 height normalization (`DESIGN_QUESTIONS.md:15-16`; `leaves/HANDOFF.md:146-149`, addressed in R3.1 by `ChosenB3PresentationR31`):
     > "B3b uses the time-one opening to compare heights. Choose a native product-collar normalization that makes those equalities literal."
     > "Use the compiled `sided_ordered_state_R3` for the positive benchmark. For B3b, pin a chosen presentation via a geometric producer with the height normalization and exact matching, or strengthen the presentation contract."
   - C2 slides (`DESIGN_QUESTIONS.md:19-20`):
     > "Specify the oriented band and elementary slide model if those stages must carry literal band-sum certificates."
   - D1 reorder (`DESIGN_QUESTIONS.md:22-24`):
     > "Specify the relative attachment equivalence for the full family and the support needed at shared faces."
   - E2 closed difference (`DESIGN_QUESTIONS.md:28-29`):
     > "Confirm the closed-difference convention. Recover the labels to complete E2, A2e and SUPPORT."
