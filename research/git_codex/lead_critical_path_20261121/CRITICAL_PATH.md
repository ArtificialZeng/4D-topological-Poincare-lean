# Shortest supported route to the topological 4D Poincaré theorem

Baseline integration `32ca0c1273`. November 16 checkpoint §§3–5 and the earlier obligation register supply the route to check. November 18 task records, the November 19 integration inventory and the cited Lean sources supply the updates. Source references below are relative to integration unless a worktree is named. **Shortest** means the route with the fewest presently justified obligations from the terminal backwards. The cost of the open geometric steps cannot yet be minimized. R16 gates and lead decisions through integration board commit `6bda9dbc3c` are included as a separate decision layer over that proof baseline. Lane names are from `coord/resumptions/20261118-return` and grouped in [LANES.md](LANES.md).

In the trees, **via** marks a checked source-level reduction and **port** marks a proposed connection, a missing producer or a missing conversion. Siblings under a reduction are conjunctive unless marked ALT. **PROVED** applies to the declaration in its stated scope. **CONDITIONAL** marks a proved implication with live inputs. **OPEN** includes missing definitions and producer arrows, whose names are given as prose. **OBSTRUCTED** marks a specific refutation or evidence of a failed instance. Parameterized assumptions already required by the source are carried along each edge.

## Terminal and original cobordism

```text
poincare_4d_topological [OPEN, NO LANE]
  Benchmark interface: analysis/official-benchmark-3f3786f/generated/poincare_4d_topological/Challenge.lean:6.
  For a Hausdorff Euclidean-4-charted M, M ≃ₕ Sphere4 → Nonempty (M ≃ₜ Sphere4).
  ALT A — Poincare4D.TopChainTerminal.terminal_of_ownProduct [CONDITIONAL, preferred]
    research/git_claude/top_chain_terminal/source/OriginalRealizationTerminal.lean:32.
    via exists_original_countable_morse_decomposition [PROVED, same puncture, cap U and actual W]
    via OwnRealizationProduct [OPEN, NO LANE]
      OriginalRealizationTerminalTarget.lean:50. Type-zero N, hN, p, exact puncture atlas c and
      IsManifold evidence hc, U : Opens ({p}ᶜ), R : OriginalRealization U → Nonempty (W U ≃ₜ ({p}ᶜ) × unitInterval).
      via ownProduct_of_blockCharts [CONDITIONAL, OriginalRealizationTerminal.lean:51]
        OwnRealizationBlockCharts [OPEN, NO LANE, OriginalRealizationTerminalTarget.lean:60]
          Identical N/hN/p/c/hc/U/R quantifiers with output CompactBlockStage.ActualCompactBlockCharts p U.
          via Section10Skeleton.OwnH7Target (definitional alias) and per-R Section10Skeleton.H7Target
            [OPEN, NO LANE, lead_section10_skeleton/source/Section10SkeletonTarget.lean:54–63]
            Per-R output Nonempty (CompactBlockStage.CompactBlockCharts (W U) (P × unitInterval)).
            Continue at H7 below.
  ALT B — Poincare4D.ActualProductEndpointUniverse.poincare_of_actual_bare_proper_product [CONDITIONAL]
    research/git_codex/universe_actual_puncture_smoothing/ActualProductEndpointUniverse.lean:12.
    via exists_actual_puncture_smoothing [PROVED, called inside endpoint]
    via binder product [OPEN, NO LANE, lines 15–32]
      ∀ U c, the puncture (with c) and U smooth, W smooth with the capped half-space product charts,
      W second countable, simply connected and simply connected at infinity, CappedEndEquivalences U,
      physical boundary = range bottom ∪ range top, the ranges disjoint, residual boundary empty,
      Euclidean model dimension = 5 → Nonempty (W U ≃ₜ ({p}ᶜ) × unitInterval).
      port OwnRealizationProduct → this universally quantified binder [OPEN, NO LANE].
```

The endpoint in A invokes universe reduction, constructs a realization for its own cap, straightens an unmarked product to respect the ends and recognizes the puncture as Euclidean. The terminal also exports `terminal_of_ownBlockCharts` and `originalRealizationTerminal_holds`. B applies to every `U` under the displayed geometric hypotheses, whereas A takes `OriginalRealization U`. A therefore already suffices for the mathematical conclusion. Proving an arbitrary-`U` conversion to B does not lie on the shortest supported route.

## H7 through H1–H6

The H7 abbreviation also appears as `Poincare4D.H2R5Port.H7TargetR3` in `research/git_claude/lead_h2_export_r5/source/H2R5PortTarget.lean:74`. All downstream data must refer to the realization used in the terminal and the actual level, carrier and marks. The first H1 witness can rechoose the exhaustion before anything depends on it.

```text
H7TargetR3 R [OPEN, NO LANE]
  via Poincare4D.Section10H6.h6ToH7Target_holds [CONDITIONAL]
    research/git_claude/lead_h6_one_chunk/source/OneChunkReductions.lean:42;
    quantifiers in OneChunkTarget.lean:232.
    via chunkTrajectoryBridgeTarget_holds [PROVED, ChunkTrajectoryBridge.lean:199 for supplied system/itinerary].
    CertifiedChunks I [OPEN, NO LANE, OneChunkTarget.lean:206]
      port ∀ i, oneChunkExchangeTarget I i = Nonempty (ExchangedChunk I i) [OPEN, NO LANE, :160,180]
        Actual carrier = exchangedCarrier, same side and its coordinate, original handle indices/matching,
        actual moved descending and honest ascending spheres, original retained crossing.
        Same-geometry r4 port: H456.oneChunkExchangeTargetR4 and ExchangedChunkR4.toOld
          [OPEN / CONDITIONAL respectively, NO LANE, lead_h456_migration/source/H456H6.lean:126,186].
        port Whole H1–H5 production and actual exchanged-carrier certification [OPEN, NO LANE].
          Expand inputs below. H456.Gate.live_h45_to_h6 supplies a conditional data port,
          not an ExchangedChunk (lead_h456_migration/source/H456Gate.lean:92).
      via ∀ i, oneChunkProductTarget I i [PROVED for certified exchanges, OneChunkTarget.lean:187]
        Section10H6.oneChunkProduct_of_cancellation (OneChunkReductions.lean:27)
        fed by cancellationProductTarget_holds (lead_h6_cancellation/source/H6CModelFinish.lean:404).
        finiteChunks_of_oneChunk (:33) gives conditional finite agreement with SharedSeams.
      port CertifiedChunks.cover and CertifiedChunks.locallyFinite [OPEN, NO LANE, OneChunkTarget.lean:210–211].
    Itinerary Cc.system [OPEN, NO LANE, OneChunkTarget.lean:82]
      Continuous base/start/stop, rooted/zero-start equivalence, two_legs, bottom cover,
      forward/backward and continuation, exact faces and side_agree, and unique marks.
      Finite gluing does not supply the itinerary, especially global unique and two_legs.
```

```text
Actual H1–H5 inputs of the H6 exchange [OPEN, NO LANE for the combined producer]
  H1.H1Target R = Nonempty (H1.H1Output R) [OPEN, H1-I3-* on one child only]
    research/git_claude/lead_h1_exchanges/source/H1Target.lean:151–159.
    via H1.Handle.H1FC.h1Target_of_i3_i4_i5 [CONDITIONAL, current lead gate AcceptH1ModuloI345, f00bc7fc4e]
      codex/research/git_codex/lead_h1_frontier_close_r16/source/H1FCMain.lean:36.
      Same anchored R′; exactly i3GeometryW R′ → i4GeometryWR21 R′ → i5GeometryW R′ → H1Target R′.
      Uses H1.h1Target_of_subtargets (H1Assembly.lean:88) with neatPieceTarget_of_level (H1NeatPiece.lean:46).
      H1.neatLevelTarget_holds [PROVED, lead_h1_neat_level/source/H1NeatLevel.lean:41]
      H1.improveTarget_zero_holds [PROVED, lead_h1_improvement1/source/H1I1Target.lean:20]
      Handle.handleNeatTargetR2_holds [PROVED, lead_h1_hnf_coordinates/source/HNFCFinal.lean:25, AcceptH1HandleChain]
      via H1.Handle.H1I2.improveTargets_of_geometry [CONDITIONAL, lead_h1_i2_geometry/source/H1I2Status.lean:14]
        Handle.i2GeometryW R [PROVED, H1.Handle.H1I2.i2GeometryW_holds]
          lead_h1_unconditional_arc_i2/source/H1ArcI2Unconditional.lean:23; same R.
          arcSiteLeaf_holds (seed, neat move, joined tips, end, connector, assembly) and disjointPaths_holds [PROVED];
          do not dispatch another I2 assembly.
        Handle.i3GeometryW R [OPEN, H1-I3-original-marked-ambient-extension and I3 successors]
          research/git_claude/lead_h1_handle_leaf/source/H1HandleTargetR2.lean:226.
          via finite_original_side_homotopies_in_band and I3DiskSource.finite_original_side_disks_in_band
            [PROVED, lead_h1_i3_finite_deformation/source/H1I3FiniteDeformation.lean:52;
             lead_h1_i3_disk_source/source/H1I3DiskSource.lean:285].
          port Embed a disk while keeping arbitrary original pointwise lower/upper reads [OBSTRUCTED, D3].
          port I3AttachingCircle.original_smooth_marked_attaching_circle and
            I3RelativeNormal.original_marked_normal_field [PROVED on the exact prepared representatives].
          port I3AttachingAnnulus.MarkedStripGerm [OPEN, H1-I3-original-marked-ambient-extension]:
            lead_h1_i3_original_marked_attaching_annulus/source/H1I3MarkedStripCompact.lean:62.
            Existing author original_marked_ambient_extension is a compact lift on the same circle.
            The R16 I3CStatements.lean names later ports from this strip to the actual finite exchange.
            extend the normal field with side/germ control, uniform short flow, global strip and literal tip joins.
            Then actual relative disk/interior and finite disjoint/transverse placement in the right original band,
            and a bridge to improvementGeometry R 2 (seqProg (stepW i3Allowed)) [OPEN, NO LANE for this port].
          port Mixed HandleSiteR2 via a full smooth source at the physical side [OBSTRUCTED, D13].
        Handle.i4GeometryWR21 R′ [OPEN, NO NOVEMBER 18 LANE; separate R16 task, lead_h1_handle_leaf/source/H1HandleTargetR21.lean:177].
        Handle.i5GeometryW R′ [OPEN, NO NOVEMBER 18 LANE; separate R16 task, lead_h1_handle_leaf/source/H1HandleTargetR2.lean:228].
        Handle.stagesMeetFrontier R [OBSTRUCTED at topStrictlyAboveFour, D4; PROVED for the selected R′]
          ALT H1F.exists_anchored_original_countable_morse_decomposition [PROVED, same U/W]
            lead_h1_frontier_anchored_realization/source/H1FAnchoredRealization.lean:168.
          via H1F.improveTargets_of_geometry_for_anchoredOriginalRealization [CONDITIONAL, :183]:
            I2–I5 applied to that selected R′; use the terminal callback on R′.
  H2R5.H2TargetR21 R [OPEN, H2-B2S4–B2S8 cover the B2 subprogramme only]
    research/git_claude/lead_h2_export_r5/source/H2R5TargetR21.lean:250–255.
    Requires H2TargetR21At O: ∃ B : BlueprintR21 O, classToTailTargetR21 B ∧ chunkMorseProvenanceTargetR21 B.
    port BlueprintR21 and explicit class-to-tail/Morse provenance [OPEN, NO LANE at the complete port].
      H2R5.classToTailTargetR21 B and chunkMorseProvenanceTargetR21 B [OPEN, NO LANE; H2R5TargetR21.lean].
      Includes same-side slab/carve and actual Morse exports, B1 π₁ of the same chunk and C1/C2 export;
      slabConventionR21, middleLevelRegularTarget and restated inTailTarget5R21 are separate obligations.
      port B2S.b2_of_leaves [CONDITIONAL, B2SReduce.lean in lead_h2_b2_spike/source]
        Exact B2S1–B2S8 definitions in B2SStatements.lean and B2SLocalStatements.lean.
        B2S1 [OBSTRUCTED, D12, NO NOVEMBER 18 LANE]; B2S2 and B2S3 [OPEN, NO NOVEMBER 18 LANE].
        Lead has chosen B2S1R2/B2S3R2/B2S6R2/B2S7R2/B2S8R2 and B2R2
          [OPEN as production, B2CStatementsR2.lean in codex-3/lead_h2_b2_chain_r16; 19:35 lead decision].
          AdmissibleInput on actual A3 slab, tie splitting, adjacent inversion swap, actual low-index crossing
          selected with clearance and exact counts [OPEN, M6/M7 for the crossing; NO LANE for the full slab port].
        B2S4 (literal_b2s4) and B2S5 (b2s5_holds) [PROVED, H2-B2S4/B2S5 families].
        B2S6 D [OPEN, H2-B2S6-original-marked-nonlocal-flow-strip and predecessor packets].
          For every ordered original low-allowed state and literal B1 Pi1Data, construct actual 1/2 trade,
          exact once crossing, changes and counts. R16 reduces the frozen trade to B2S2 D and
          B2CTradeCrossingSupply D, with a checked finite ordered iteration candidate. Built newborn strip is partial.
        B2S7 D [OBSTRUCTED at protected crossings, D10, H2-B2S7-protected-collar-critical-obstruction].
          Actual PairRemoval under closed-orbit, height-defect sweep and survivor-center clearance [CONDITIONAL].
          Cleared supplier and producer of the premises on the same chunk [OPEN, H2-B2S7-original-*].
        B2S8Reverse D [PROVED, H2-B2S8-original-dual-collar].
        B2S8Eliminate D [OPEN, H2-B2S8-original-return-state; direction mismatch D11].
          B2S2/B2S3/B2S6/B2S7 on reversedBoundaryData D plus Pi1Data on the original Z.
  H3.H3StatementR4 R [OPEN, Whitney-H3-original-* cover a local geometric subroute]
    research/git_claude/lead_h3_design/source/H3TargetR4.lean:127–132; H3AssemblyR4.lean:95–108.
    via h3StatementR4_of_subtargets [CONDITIONAL, h3b_of_jointR4 supplies algebra FROM Q]
      JointExportR4 B, Hypotheses B and H3aTargetR4/H3cTargetR4/H3dTargetR4 [OPEN, NO LANE for whole certificates].
      BSystemR2.casson / cover / signs, level intersection and pushed collars [OPEN, NO LANE];
        H3TargetR2.lean:167 (BSystemR2); H3Target.lean:310 (Hypotheses B).
      PostPassTowers and RequestFamily [OPEN, NO LANE for the whole certificates];
        lead_h2_export_r5/source/H2R5PortPostPassTower.lean:97 and H2R5PortBridgeTarget.lean:36.
      port The two literal selected sheets and original Whitney pair [PROVED under given original BSystem and admissions].
        Poincare4D.H3 native mixed lens and endpoint orientation packets (LANES H3a–c).
        port SelectedSphereAdmission B k j, original native/R2 transition and orientation identifications
          [OPEN to the exact general consumer, Whitney-H3-original-selected-sphere-native-admission and corner-orientation].
        port Prescribed framing (whole frontier winding, extension), relatively embedded disk and
          original DET / pass action [OPEN, NO LANE for complete native producer].
  H456.H4StatementR4 R [OPEN, B7/GPL/Casson only via the placement subroute]
    lead_h456_migration/source/H456H4H5.lean:164; h4_assemblyR4 (:28) [CONDITIONAL].
    H45.H4aTarget (thread B, X and minus) and H45.H4bTarget (return all three, covering the exact
      required collar or shadow) [OPEN, NO LANE for entire families, lead_h45_design/source/H45Target.lean:135,141].
      via H45.threading_of_supplied [CONDITIONAL, H45Assembly.lean:38] from H45.suppliedThreadingTarget (:69).
        H2R5PortBridge.placementInputTarget ρ [OPEN, NO LANE for a full original request];
          H2R5PortBridgeTarget.lean:118–129. Its geometry is the same SixStageGeometry of ρ.sourceFrame.framed.
        ThreadingContract.RelativeOpenStandard (H45.placementOf I) [OPEN, NO LANE for production];
          lead_threading_contract/source/ThreadingChartTarget.lean:96.
          The same retained model must be homeomorphic to OpenHandle Q with pointwise collar_eq.
      H45.returnTarget ρ Z [OPEN, NO LANE, H45Target.lean:95], the actual SameTrackTube and specified coverage.
  H456.H5StatementR4 R [OPEN, NO LANE]
    lead_h456_migration/source/H456H4H5.lean:167; h5_assemblyR4 (:59) [CONDITIONAL].
    BSideR4, H45.XSide, H5OutputR4.portH5R4 and RemainingGeometryR3.whitney_formula
      [OPEN as production, NO LANE]; exact concatenated motion, relative supports, original moved sheets/belts
      and final_deltaR4. H3 local disk geometry alone supplies none of the whole actions.
```

## Placement, Casson standardness and the finite B7 programme

The following is the intended H4 supplier route. It is the closest source-named geometric route, with missing ports between finite reembedding, controlled infinite placement and threading. In this subsection `C/<scope>` means `research/git_codex/<scope>/source`, and `L/<scope>` means `research/git_claude/<scope>/source`. No proof after the reported conditional reduction is presumed.

```text
H4 original marked returns [OPEN, NO LANE at H4 itself]
  port PlacementContractR2.controlledSBPlacementTargetR2 [OPEN, NO LANE for the full target]
    C/lead_placement_contract_r2/ControlledSBPlacementTargetR2.lean:93.
    C/lead_section10_request_bridge/PlacementAlias.lean imports PlacementAliasR2.lean,
    which exports these exact producer and comparison types to PlacementInput.
    via PlacementContractR2.controlledSBPlacement_of_three [CONDITIONAL, PlacementProjectionR2.lean:24]
      PlacementContractR2.sourceTheorem51Target [OPEN, NO LANE for the entire six-stage source, :31]
        Controlled placement of the corrected source, no terminals, exact markings and smooth retained/regular inclusions.
        sourceTheorem51TargetR3 [OPEN, NO LANE; C/lead_placement_contract_r3/ControlledSBPlacementTargetR3.lean:28]
        is a nearby revision, with no checked implication from the finite leaves to this H4 contract.
        port printed 5.1 rows 5–8, relative Mitosis, engulfing, and infinite placement iteration [OPEN, NO LANE for whole port]
          C/lead_placement_contract_r2/Theorem51DecompositionR2.lean:7–32; see prior register R08.5–8.
          Casson-actual-upper-branch-geometric-core / first-upper-branch-parent-arc /
          first-successor-spine-equivalence / first-successor-spine-cofibration /
          first-spine-remaining-chart-joins supply branch geometry for this intended port.
          Literal whole-region shrinkage with fixed root rim [OBSTRUCTED, D7].
        port R2.theorem42Target via Row4Design.theorem42Target_of_strong [CONDITIONAL]
          L/lead_thm51_rows34/R34Row4.lean:134 and L/lead_row4_design/R4DAssembly.lean:203.
          Row4Design.theorem42Strong [OPEN, B7-Theorem42-actual-topological-placement and B7 actual rim/π₁ chains]
            via theorem42Strong_of [CONDITIONAL, R4DAssembly.lean:275; frozen branch is blocked]
              Row4Design.theorem41Strong [OPEN, GPL-native-original-* on A9, R4DStatements.lean:166]
                via theorem41Strong_of [CONDITIONAL, R4DAssembly.lean]
                  Row4Design.a9Target [OPEN, GPL-native-original-compact-window-supply and compression-*]
                    R4DStatements.lean:89; actual Row3 compression and cores, normal crossings, Whitney pairing.
                    smoothStageTarget [PROVED, ParentCollarLead.smoothStageTarget_holds_nov18]
                      C/lead_a2_nov18_smooth_stage/Nov18SmoothStageClosed.lean:30.
                    GPL.Global.globalDiskTransversalityTarget [PROVED, GPL.Global.globalDiskTransversality_holds]
                      C/lead_row4_general_position/GPLGlobalStatements.lean:136;
                      C/lead_gpl_native_joint_finite_isotopy/GPLGlobalResult.lean:36.
                    port A9 literal full source/ambient admissions and pairing [OPEN, GPL-native-original-*].
                      The identity smooth compression and whole two-sided collar routes are obstructed (D5–D6).
                  Row4Design.lemma31Target [OPEN, NO LANE] via geometric dual/moves and neglect
                    (lemma31MovesTarget, geometricDualNegligibleTarget, R4DStatements.lean:134–149).
                  Row4Design.towerNeighbourhoodTarget [OPEN, NO LANE, R4DStatements.lean].
              Row4Design.subTowerTarget [OBSTRUCTED, B7a-*; B7A.not_subTowerTarget, D1].
              Row4Design.graftTarget [OBSTRUCTED at genuine depth-zero seams, B7b-exact-graft, D2].
              Row4Design.graftPi1Target [OBSTRUCTED as a usable route through that Graft, D2].
            ALT B7Theorem42Actual.actualPlacement [CONDITIONAL on theorem41Strong]
              C/lead_b7_theorem42_actual_topological_placement/B7Theorem42ActualPlacement.lean.
              The actual InternalTower and Agreement at 0, 1, 2, plus marked upper-image containment.
              port Upgrade to Reembedding.smooth for a compatible literal graft [OPEN, B7-actual rim/collar/scale/cylinder].
              port Same map InternalTower.Negligible on the whole complement [OPEN, B7 actual roof/exterior/meridian].
          port Row 4 remainder (restrictTowerTarget, embeddedShadowStrong, collarCorrectionTarget,
            Theorems 4.3/4.4 and remaining geometric leaves) [OPEN, NO LANE at whole producers, R4DStatements.lean].
      Port between PlacementContractR3/R4 and the older R1/R2 consumers [OPEN, NO NOVEMBER 18 LANE, D17].
        Current lead-approved repair changes RetainedGeometry.regular_eq to regular = (D.q '' D.limitSet)ᶜ.
        ActualOffLimitStage.isOpen_offLimit and retained_subset_offLimit [PROVED]
          (C/lead_casson_actual_off_limit_smooth_atlas/ActualOffLimitStageDomain.lean:42,99).
        RetainedGeometryR4 production and source/consumer migration [OPEN, separate R16 work].
      PlacementContractR2.rawModelComparisonTarget S [OPEN, NO LANE for full placed output; :45].
        Casson-actual-SBDefiningData / explicit-seam-atlas / stable-stage-compat give original chart/retained pieces.
        Still require exact marked model agreement for each S and attachment into its 4D host.
      PlacementContractR2.collarLiftTarget C S [OPEN, NO LANE; same target file].
  port Controlled relative shrinking, marked infinite standardness and threading in the H4 return
    [OPEN, NO LANE for an end-to-end supplier].
    Independent host geometry beyond finite atlas and quotient comparison. The Theorem 9.1 tool is
    already proved (checkpoint §4); its hypotheses must hold on a valid placed decomposition.
    Shortest usable port should take the corrected, reembedded upper family and control the lift
    relative to the attaching collar. No current theorem executes this port.
```

### Where the Whitehead Loop-Theorem work branches off

```text
Historical R3/R2 RetainedGeometry.regular_eq with regular set chosen to be the off-limit locus [OPEN, retired route per lead]
  C/lead_placement_contract_r3/PlacementGeometryR3.lean:108 and C/lead_placement_contract_r2/PlacementGeometryR2.lean:109.
  port Exclude ambient half-space charts on ALL collapsed ends for that choice [OPEN, NO LANE for arbitrary branching].
    Intrinsic recognition at an eventual unary end [OBSTRUCTED if hmer, D8].
      ActualFrontier.not_mem_unaryFrontier_three_chart [CONDITIONAL]
        C/lead_casson_actual_unary_end_intrinsic_obstruction/ActualUnaryFrontierIntrinsicObstruction.lean:112.
        hmer : ∀ (s : Bool) (k : ℤ), actualOuterMeridian s ^ k = 1 → k = 0
          [OPEN, Casson-actual-Whitehead-* / boundary Loop-Theorem lines].
          ALT A — actual outer inclusion injectivity equivalent to hmer, checked at the original mark.
            ActualDesignDatum.actualOuterCompression_of_not_injective [CONDITIONAL,
              C/lead_casson_actual_whitehead_outer_compression/WhiteheadOuterCompression.lean:243].
              ActualDesignDatum.BoundaryLoop252 [OPEN, Casson-actual-Whitehead-boundary-loop-producer and
                Casson-actual-Loop-SingularCell-typed-quotient-repair; WhiteheadBoundaryPL.lean:22].
              ∀ b, Nonempty (ActualDesignDatum.WhiteheadExteriorTriangulation b)
                [OPEN, NO LANE for the supplied triangulations; WhiteheadBoundaryPL.lean:45].
              Actual transport to a WhiteheadDiskCut.BoundaryBicollar of the PL disk
                [OPEN, Casson-actual-PL-compression-cut-bridge].
              WhiteheadDiskCut.signedCore_intersects_actual_essential_disk [PROVED;
                C/lead_casson_actual_whitehead_meridian_boundary_topology/WhiteheadBoundaryNonseparation.lean:154].
          ALT B — Direct original deleted-core exterior calculation [OPEN, NO LANE in named runs for the full detector].
            Computed signed annular crossings a3678847f5 [PROVED, C/lead_casson_actual_whitehead_annular_projection].
            actualOuterMeridian_zpow_eq_one_iff_coreComplement [PROVED,
              C/lead_casson_actual_whitehead_core_exterior_retraction/ActualWhiteheadCoreExteriorDeformation.lean:227].
            actualOuterMeridian_all_of_true_infiniteOrder [PROVED implication,
              C/lead_casson_actual_whitehead_outer_reflection/ActualWhiteheadOuterReflection.lean:162].
            Need one positive-sign infinite-order detector and its mark read; no proof of that detector found.
```

The old route was trying to prove an equality of loci. For the proposed off-limit regular set, its difficult inclusion excludes half-space charts at collapsed ends. The unary obstruction is a conditional contribution to that exclusion. Nothing in the R3 equality by itself says that a collapsed end has a chart. The explicit off-limit R4 contract deletes the equality-to-intrinsic-locus requirement. The same `hmer` supports marked finite and punctured peripheral injectivity under geometric pushout inputs. The revised selected route requires neither the intrinsic exclusion theorem nor peripheral persistence. Its live work is atlas transport, the actual host placement and migration of the consumers. In particular `BoundaryLoop252`, `Moise252` and the exterior triangulations occur **only** in ALT A of this side branch. ALT B has fewer geometric prerequisites for this particular meridian; a cheaper complete supplier is still open. No intrinsic Whitehead recognition task should take precedence over freezing the actual relative placement and shrinking port.

## Source locators for the selected geometry

- `Poincare4D.H1.Handle.I3AttachingCircle.original_smooth_marked_attaching_circle` and `original_marked_circle_with_whiskers` are in `C/lead_h1_i3_original_smooth_attaching_circle/H1I3OriginalSmoothAttachingCircle.lean:117,125`. `I3RelativeNormal.original_marked_normal_field` is in `C/lead_h1_i3_original_relative_annular_normal_field/H1I3OriginalMarkedNormalField.lean:60`. `OriginalMarkedAnnulus.fill_original_marked_disk` is in `C/lead_h1_i3_original_marked_attaching_annulus/H1I3OriginalMarkedAnnulusFilling.lean:45`.
- `Poincare4D.H3.OriginalImmersedLens.original_mixed_on_chosen_collar` with `SelectedSphereAdmission B k j` is in `C/lead_whitney_h3_original_protected_mixed_transversality/H3OriginalProtectedMixed.lean:51`. This supplies local general position for original sheets under its admissions. The old baseline register flags the prescribed framing and DET assembly as a missing producer, which remains open here.
- The same-realization H2 comparisons are in `L/lead_h2_export_r5/H2R5TargetR21.lean:174,204,218,233,240`. The B2 recurrence under its supplied local pieces ends in `C/lead_h2_b2_spike/B2SReduce.lean:22`. No typed edge was found from that recurrence alone to the full blueprint, including the actual slab and export bindings.
