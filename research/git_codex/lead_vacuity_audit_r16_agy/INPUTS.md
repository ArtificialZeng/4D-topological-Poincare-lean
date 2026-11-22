# Critical-Path Frozen Input Inventory (`INPUTS.md`)

Audit baseline: `/Users/zeng/Lean4D-worktrees/integration` (`32ca0c1273`), plus R16 accepted/author scopes cited below (excluding sibling `lead_vacuity_audit_r16_cx`).
Paths are integration-relative unless prefixed by a worktree name (e.g. `codex/...`).
Status legend:
- **INHABITED** — compiled Lean theorem/construction produces an inhabitant (named).
- **EMPTY** — compiled Lean theorem proves `IsEmpty` / `¬ Nonempty` under the consumer's hypotheses (named).
- **CONDITIONALLY INHABITED** — compiled reduction produces an inhabitant modulo named open premises.
- **UNKNOWN** — no compiled inhabitant or emptiness theorem yet (candidates prioritized for T2).

---

## 0. Terminal Endpoint & Original Cobordism (`poincare_4d_topological`)

| Input (structure / class / Prop) | Definition (`file:line`) | Intended Producer | Status |
|---|---|---|---|
| `M ≃ₕ Sphere4` with `[TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]` | `analysis/official-benchmark-3f3786f/generated/poincare_4d_topological/Challenge.lean:6` | External benchmark hypothesis | **INHABITED** (`Sphere4`, `Homeomorph.refl` / `HomotopyEquiv.refl`) |
| `OriginalCountableMorseDecomposition.OriginalRealization U` | `research/git_codex/actual_original_countable_morse_decomposition/OriginalCountableMorseDecomposition.lean:22` | `exists_original_countable_morse_decomposition` (`:83`) & anchored `H1F.exists_anchoredOriginalRealization` (`lead_h1_frontier_anchored_realization/source/H1FAnchoredRealization.lean:136`) | **INHABITED** (`exists_original_countable_morse_decomposition`; `exists_anchoredOriginalRealization`) |
| `TopChainTerminal.OwnRealizationProduct` | `research/git_claude/top_chain_terminal/source/OriginalRealizationTerminalTarget.lean:50` | `ownProduct_of_blockCharts` (`OriginalRealizationTerminal.lean:51`) | **CONDITIONALLY INHABITED** (on `OwnRealizationBlockCharts`) |
| `TopChainTerminal.OwnRealizationBlockCharts` (= `Section10Skeleton.OwnH7Target` = `H2R5Port.OwnH7TargetR3`) | `research/git_claude/top_chain_terminal/source/OriginalRealizationTerminalTarget.lean:60` | NO PRODUCER (open assembly from H7) | **UNKNOWN** |
| `CompactBlockStage.CompactBlockCharts (W U) (P × unitInterval)` / `ActualCompactBlockCharts p U` | `research/git_codex/compact_block_stage_gluing/source/CompactBlockStageCore.lean` (consumed by `Section10SkeletonTarget.lean:54`) | `Section10H6.chunkTrajectoryBridgeTarget_holds` (`ChunkTrajectoryBridge.lean:199`) | **CONDITIONALLY INHABITED** (on `ChunkSystem U` + `Itinerary S`) |
| Bare-product ALT B hypotheses (`ActualProductEndpointUniverse.poincare_of_actual_bare_proper_product` binder) | `research/git_codex/universe_actual_puncture_smoothing/ActualProductEndpointUniverse.lean:15-32` | Bypassed by ALT A (`terminal_of_ownProduct`); `exists_actual_W_package` gives one `U` | **INHABITED** on own `U` (`exists_actual_W_package`); universal-`U` binder has NO PRODUCER |

---

## 1. Section 10 H1 — Improved Ends (`lead_h1_exchanges`, `lead_h1_handle_leaf`)

| Input | Definition (`file:line`) | Intended Producer | Status |
|---|---|---|---|
| `H1.BandProvenance R T` | `research/git_claude/lead_h1_exchanges/source/H1Target.lean:43` | `H1Stage0` / `H1.neatLevelTarget_holds` (`lead_h1_neat_level/source/H1NeatLevel.lean:41`) | **INHABITED** (`H1Stage0` / `H1NeatLevel`) |
| `H1.NeatFrontier U A` | `research/git_claude/lead_h1_exchanges/source/H1Target.lean:56` | `H1.neatLevelTarget_holds` (`H1NeatLevel.lean:41`) | **INHABITED** (`H1.neatLevelTarget_holds`) |
| `H1.ProtectedTails R` | `research/git_claude/lead_h1_exchanges/source/H1Target.lean:105` | `H1Stage0` + `H1.neatLevelTarget_holds` | **INHABITED** (`H1Assembly.lean` / `H1Stage0.lean`) |
| `H1.ProtectedTails.Cumulative T k` | `research/git_claude/lead_h1_exchanges/source/H1Target.lean:113` | `improveTarget R 0..4` (`H1Target.lean:141`) | **INHABITED** for `k ≤ 2` (`improveTarget_zero_holds`, `i2GeometryW_holds` + `handleNeatTargetR2_holds`); **UNKNOWN** for `k = 3, 4, 5` |
| `H1.LocalImprovement T` | `research/git_claude/lead_h1_exchanges/source/H1Target.lean:121` | `improveTarget R k` | **INHABITED** for `k = 0, 1` (`improveTarget_zero_holds`, `i2GeometryW_holds`); **UNKNOWN** for `k = 2, 3, 4` |
| `H1.Handle.HandleSiteR2 X N mode` | `research/git_claude/lead_h1_handle_leaf/source/H1HandleTargetR2.lean:103` | I2–I5 geometry leaves (`i2GeometryW_holds` for `k=1`; NO PRODUCER yet for I3–I5) | **MIXED PLACEMENT EMPTY**: `mixed_handleSiteR2_impossible` (`codex-2/research/git_codex/lead_h1_i3_chain_r16/source/I3CMixedObstruction.lean:67`); `.interior`/`.half` **INHABITED** (`arcSiteLeaf_holds`, `H1ArcI2Unconditional.lean:19`) |
| `H1.Handle.HandleResultR2 X N mode S O` | `research/git_claude/lead_h1_handle_leaf/source/H1HandleTargetR2.lean:157` | `handleNeatTargetR2_holds` (`lead_h1_hnf_coordinates/source/HNFCFinal.lean:25`) | **INHABITED** (`handleNeatTargetR2_holds`, for admissible `.interior`/`.half` sites) |
| `H1.Handle.CollarData X N S O` | `research/git_claude/lead_h1_handle_leaf/source/H1HandleTargetR21.lean:70` | `handleCollarTarget_holds` | **INHABITED** (`handleCollarTarget_holds`, register `R15.H1.COLLAR`) |
| `H1.Handle.TubeData X N S O C` | `research/git_claude/lead_h1_handle_leaf/source/H1HandleTargetR21.lean:111` | `handleTubularTarget_holds_unconditional` | **INHABITED** (`handleTubularTarget_holds_unconditional`, register `R15.H1.TUBULAR`) |
| `H1.Handle.HandleModelR21 X N S O` | `research/git_claude/lead_h1_handle_leaf/source/H1HandleTargetR21.lean:38` | `handleNormalFormTarget_holds` | **INHABITED** (`handleNormalFormTarget_holds` + `handleCollarTarget_holds` + `handleTubularTarget_holds_unconditional`) |
| `H1.Handle.ComponentsMeetFrontier U s X` & `stagesMeetFrontier R` | `research/git_claude/lead_h1_handle_leaf/source/H1HandleTargetR21.lean:162,183` | `H1F.exists_anchoredOriginalRealization` (`H1FAnchoredRealization.lean:136`) | **EMPTY/FALSE for arbitrary unanchored `R`** (`H1FC.not_stagesMeetFrontier_of_topStrictlyAboveFour`, `codex/lead_h1_frontier_close_r16/source/H1FCMain.lean:44`); **INHABITED** for anchored `R'` (`H1F.anchoredOriginalRealization_stagesMeetFrontier`) |
| `H1.H1Output R` | `research/git_claude/lead_h1_exchanges/source/H1Target.lean:153` | `H1FC.h1Target_of_i3_i4_i5` (`codex/lead_h1_frontier_close_r16/source/H1FCMain.lean:36`) | **CONDITIONALLY INHABITED** (on `i3GeometryW R'`, `i4GeometryWR21 R'`, `i5GeometryW R'` for anchored `R'`) |
| `Section10SkeletonR2.ImprovedEndsR2 R` | `research/git_codex/lead_section10_skeleton/source/Section10ControlR2.lean:42` | `H1Output.ends` | **CONDITIONALLY INHABITED** (on `H1Output R`) |

---

## 2. Section 10 H2 — Blueprint Export & B2 Handle Trading (`lead_h2_export_r5`, `lead_h2_b2_spike`)

| Input | Definition (`file:line`) | Intended Producer | Status |
|---|---|---|---|
| `Section10Skeleton.RelTriad U` | `research/git_codex/lead_section10_skeleton/source/Section10Geometry.lean:99` | H2 blueprint / carved slabs (NO full producer) | **INHABITED** (model triads in `B2CSeedObstruction` / sanity; actual blueprint chunks OPEN) |
| `Section10Skeleton.Relative23 Z` | `research/git_codex/lead_section10_skeleton/source/Section10Geometry.lean:123` | `B2S.PresentationBridge` (B3, NO PRODUCER) | **UNKNOWN** |
| `TriadContractR51.OneTriad51` | `research/git_codex/lead_triad_contract_r51/source/TriadContractR51Target.lean:31` | NO PRODUCER on actual chunks (B3 gap) | **UNKNOWN** |
| `H2R5.CanonicalPresentationR5 U` | `research/git_claude/lead_h2_export_r5/source/H2R5Target.lean:58` | NO PRODUCER | **UNKNOWN** |
| `H2R5.CollarSlabEquivalence C Z` | `research/git_claude/lead_h2_export_r5/source/H2R5Target.lean:110` | NO PRODUCER (note `LiteralIdentity` at `:137` is refuted in `H2R5Sanity`) | **UNKNOWN** |
| `H2R5.SmoothRealizationR5 C` | `research/git_claude/lead_h2_export_r5/source/H2R5Target.lean:178` | NO PRODUCER | **UNKNOWN** |
| `H2R5.ChunkMorse C` | `research/git_claude/lead_h2_export_r5/source/H2R5Target.lean:157` | `B2S.PresentationBridge` (NO PRODUCER) | **UNKNOWN** |
| `H2R5.MiddleLevelRegular C` | `research/git_claude/lead_h2_export_r5/source/H2R5TargetR21.lean:68` | `middleLevelRegularTarget` (`:240`, NO PRODUCER) | **UNKNOWN** |
| `H2R5.BoundaryCollar U` | `research/git_claude/lead_h2_export_r5/source/H2R5TargetR21.lean:81` | `slabConventionR21` (`:218`, NO PRODUCER) | **UNKNOWN** |
| `H2R5.CarvedSlab K Z` | `research/git_claude/lead_h2_export_r5/source/H2R5TargetR21.lean:90` | `slabConventionR21` (`:218`, NO PRODUCER) | **UNKNOWN** |
| `H2R5.PresentationExportR21 Q` | `research/git_claude/lead_h2_export_r5/source/H2R5TargetR21.lean:112` | `chunkExportTargetR21` (`:134`, NO PRODUCER) | **UNKNOWN** |
| `H2R5.BlueprintR21 O` / `BlueprintCore E` | `H2R5TargetR21.lean:138` / `H2R5Target.lean:229` | `H2TargetR21` (`H2R5TargetR21.lean:254`, NO PRODUCER) | **UNKNOWN** |
| `H2R5.ChunkTailProvenanceR21 B` | `research/git_claude/lead_h2_export_r5/source/H2R5TargetR21.lean:192` | `chunkMorseProvenanceTargetR21` (`:204`, NO PRODUCER) | **UNKNOWN** |
| `H2R5.SlabConventionR21 B` | `research/git_claude/lead_h2_export_r5/source/H2R5TargetR21.lean:212` | `slabConventionR21` (`:218`, NO PRODUCER) | **UNKNOWN** |
| `B2S.BoundaryData Z` | `research/git_codex/lead_h2_b2_spike/source/B2SData.lean:23` | A3 carved slab (NO actual producer) | **INHABITED** on model triads (`B2CSeedObstruction.lean`); actual slab producer OPEN |
| `B2S.MorseState D` | `research/git_codex/lead_h2_b2_spike/source/B2SData.lean:49` | `B2S1` (`B2SStatements.lean:17`) / `B2S1R2` (`B2CStatementsR2.lean:38`) | **EMPTY on bad `D`**: `exists_not_b2s1` (`codex-3/lead_h2_b2_chain_r16/source/B2CSeedObstruction.lean`); **INHABITED** on admissible product slabs (`B2CProductSeedR2`) |
| `B2S.Pi1Data Z` | `research/git_codex/lead_h2_b2_spike/source/B2SData.lean:90` | H2 B1 from H1 (NO PRODUCER) | **UNKNOWN** |
| `B2S.NativePair S` & `B2S.OneCrossing C` | `B2SData.lean:97` & `B2SStatements.lean:25` | B2S3/B2S6/B2S8 crossing selectors (NO full producer) | **CONDITIONALLY INHABITED** (rebased crossings in `B2SCollarRebase.lean:135`; universal `B2S7` refuted: `not_b2s7_of_protected_crossing`, `universal_b2s7_iff_no_crossing`) |
| `B2S.B2S2 D` (ordering input to `B2S8Eliminate`) | `research/git_codex/lead_h2_b2_spike/source/B2SStatements.lean:19` | B2S2 (NO PRODUCER) | **EMPTY/REFUTED** on admissible triads: `exists_admissible_not_b2s2_R2` (`codex-3/lead_h2_b2_chain_r16/source/B2COrderObstruction.lean`) |
| `B2S.DiskInput L` & `B2S.RadialDisk D` | `research/git_codex/lead_h2_b2_spike/source/B2SLocalStatements.lean:69,85` | `b2s5_holds` (`lead_h2_b2s5_literal_assembly/source/B2S5LiteralAssembly.lean:13`) | **INHABITED** (`b2s5_holds` produces `RadialDisk D` for any `DiskInput L`) |
| `B2S.AdmissibleInput Z D` & `B2CCrossingClearance D X` (R16 R2) | `codex-3/research/git_codex/lead_h2_b2_chain_r16/source/B2CStatementsR2.lean:24,41` | A3 slab producer / B2 selectors (NO PRODUCER) | **UNKNOWN** |

---

## 3. Section 10 H3 — Middle-Level Casson/Whitney Towers (`lead_h3_design`, `lead_h2_export_r5/H2R5Port*`)

| Input | Definition (`file:line`) | Intended Producer | Status |
|---|---|---|---|
| `H3.Hypotheses B` | `research/git_claude/lead_h3_design/source/H3Target.lean:310` | H2 (`classToTailTargetR21`, `chunkMorseProvenanceTargetR21`, `middleLevelRegularTarget`, `slabConventionR21`, NO PRODUCER) | **UNKNOWN** |
| `H3.FlowExportR3 B` (incl. `EvenConvention`) | `research/git_claude/lead_h3_design/source/H3TargetR3.lean:57` | H2 flow export (NO PRODUCER) | **UNKNOWN** |
| `H3.PairCompatibilityR4 Γ i` & `H3.CellularExportR4 Bc` | `research/git_claude/lead_h3_design/source/H3TargetR4.lean:45,58` | H2 cellular export (NO PRODUCER) | **UNKNOWN** |
| `H3.JointExportR4 B` | `research/git_claude/lead_h3_design/source/H3TargetR4.lean:100` | H2 joint export (NO PRODUCER; high risk: `orbitSamples`/`ConnectingR4`/`compare3`/`identified`/`initialEmpty`) | **UNKNOWN** |
| `H2R5PortBridge.RawMiddle B` | `research/git_claude/lead_h2_export_r5/source/H2R5PortPostPassRaw.lean:19` | `H3aTargetR4` (NO PRODUCER) | **UNKNOWN** |
| `H3.SlabLevelsR2 T` | `research/git_claude/lead_h3_design/source/H3TargetR2.lean:152` | `H3aTargetR4` (NO PRODUCER) | **UNKNOWN** |
| `H3.OrientedSheets M d a` | `research/git_claude/lead_h3_design/source/H3TargetR2.lean:46` | H3a sheet smoothing (NO general producer; D15 notes continuous spheres lack native smoothness) | **UNKNOWN** |
| `H3.BSystemR2 T L i` | `research/git_claude/lead_h3_design/source/H3TargetR2.lean:167` | `H3aTargetR4` (NO PRODUCER) | **UNKNOWN** |
| `H3.KSourceR2 b`, `XCertificateR2 T m i`, `XDisjointR3 T m i` | `H3TargetR2.lean:196,248`; `H3TargetR3.lean:85` | `H3aTargetR4` (NO PRODUCER) | **UNKNOWN** |
| `H3.H3aCertificateR3 T` & `G0middleR3 Φ T a` | `research/git_claude/lead_h3_design/source/H3TargetR3.lean:98,128` | `H3aTargetR4` (NO PRODUCER) | **UNKNOWN** |
| `H2R5PortBridge.PassNormalization T` | `research/git_claude/lead_h2_export_r5/source/H2R5PortPostPassRaw.lean:52` | `H3cTargetR4` (algebraic part via `h3b_of_jointR4`; geometric spheres OPEN) | **UNKNOWN** |
| `H2R5PortBridge.PostPassConfiguration N` | `research/git_claude/lead_h2_export_r5/source/H2R5PortPostPassTower.lean:26` | `H3cTargetR4` (NO PRODUCER) | **UNKNOWN** |
| `H3.HandlePassCertificate N C` / `HandlePassCertificateR2` | `H3Target.lean:245` / `H3TargetR2.lean:312` | `H3cTargetR4` (NO PRODUCER) | **UNKNOWN** |
| `H2R5PortBridge.PostPassTowers N C` | `research/git_claude/lead_h2_export_r5/source/H2R5PortPostPassTower.lean:97` | `H3dTargetR4` (NO PRODUCER) | **UNKNOWN** |
| `H2R5PortBridge.RequestFamily N C X` | `research/git_claude/lead_h2_export_r5/source/H2R5PortBridgeTarget.lean:36` | `requestFamilyTarget` (`:49`, `H3dTargetR4`, NO PRODUCER) | **UNKNOWN** |
| `H3.H3dCertificateR3 Φ A X J` | `research/git_claude/lead_h3_design/source/H3TargetR3.lean:149` | `H3dTargetR4` (NO PRODUCER) | **UNKNOWN** |
| `H3.PackageR4 B Q` (wraps `PackageR3 B Q.flowExport`) | `research/git_claude/lead_h3_design/source/H3TargetR4.lean:124` | `h3_assemblyR4` (`H3AssemblyR4.lean:98`) | **CONDITIONALLY INHABITED** (on `JointExportR4 B`, `H3aTargetR4`, `H3cTargetR4`, `H3dTargetR4`) |

---

## 4. Section 10 H4 & H5 — Threading, Return & Whitney Moves (`lead_h45_design`, `lead_h456_migration`)

| Input | Definition (`file:line`) | Intended Producer | Status |
|---|---|---|---|
| `H2R5PortBridge.PlacementInput ρ` | `research/git_claude/lead_h2_export_r5/source/H2R5PortBridgeTarget.lean:118` | `placementInputTarget ρ` (`:127`, NO PRODUCER; consumes R2 `PlacementAlias`, D17 drift) | **UNKNOWN** |
| `H45.Threaded ρ` | `research/git_claude/lead_h45_design/source/H45Target.lean:55` | `threadingTarget ρ` / `suppliedThreadingTarget ρ` (`:65,69`, NO PRODUCER) | **CONDITIONALLY INHABITED** (on `PlacementInput ρ` + `RelativeOpenStandard (placementOf I)`) |
| `H45.TowerTube ρ` | `research/git_claude/lead_h45_design/source/H45Target.lean:83` | `returnTarget ρ Z` (`:95`, NO PRODUCER) | **UNKNOWN** |
| `H45.H4Output Pk` / `H456.H4OutputR4 Pk` | `H45Target.lean:121` / `H456H4H5.lean:23` | `h4_assemblyR4` (`H456H4H5.lean:28`) | **CONDITIONALLY INHABITED** (on `H4aTarget Pk.toR3` and `H4bTarget Pk.toR3`) |
| `H3.OneMoveActionR4` / `H456.BSideR4 Pk Ho` / `H45.BSide Pk Ho` | `H3TargetR4.lean:138` / `H456H4H5.lean:36` / `H45Target.lean:207` | `H5BTarget` (NO PRODUCER; DET unstated) | **UNKNOWN** |
| `H45.XSide Pk Ho Bmove` | `research/git_claude/lead_h45_design/source/H45Target.lean:237` | `H5XTarget` (NO PRODUCER) | **UNKNOWN** |
| `H3.FinalBeltDataR4` & `H3.FinalPairingR4` | `research/git_claude/lead_h3_design/source/H3TargetR4.lean:166,183` | H5 final belt/pairing (NO PRODUCER) | **UNKNOWN** |
| `H456.H5OutputR4 Pk Ho` | `research/git_codex/lead_h456_migration/source/H456H4H5.lean:50` | `h5_assemblyR4` (`:59`) | **CONDITIONALLY INHABITED** (on `BSideR4`, `XSide`, `FinalBeltDataR4`, `FinalPairingR4`) |
| `H456.H5OutputR4.toPortComplex` side premises `hs`, `hb`, `hl` | `research/git_codex/lead_h456_migration/source/H456H4H5.lean:85-88` | NO PRODUCER (high risk: `hs` forces the Casson half of `Bmove` inside `K⁺` tubes alone!) | **UNKNOWN** |
| `H2R5Port.RemainingGeometryR3 R` | `research/git_claude/lead_h2_export_r5/source/H2R5PortTarget.lean:23` | DESIGN-OPEN signature (NO PRODUCER) | **UNKNOWN** |
| `H2R5Port.WhitneyActionR3 N H M` | `research/git_claude/lead_h2_export_r5/source/H2R5PortAction.lean:33` | `H5OutputR4.toPortComplex` (`H456H4H5.lean:84`) | **CONDITIONALLY INHABITED** (on `H5OutputR4` + `hs`, `hb`, `hl`) |

---

## 5. Section 10 H6 & H7 — Exchanged Chunks, Cancellation & Itinerary (`lead_h6_one_chunk`, `lead_h456_migration`)

| Input | Definition (`file:line`) | Intended Producer | Status |
|---|---|---|---|
| `Section10H6.TopCertificate Z` | `research/git_claude/lead_h6_one_chunk/source/TopChunkTarget.lean:52` | H6 exchange producer (NO actual producer) | **UNKNOWN** (consumed by `cancellationProductTarget_holds`) |
| `Section10H6.CancellingPresentation Z` | `research/git_claude/lead_h6_one_chunk/source/TopChunkTarget.lean:82` | H6 exchange producer (NO actual producer) | **UNKNOWN** (consumed by `cancellationProductTarget_holds`) |
| `Section10Skeleton.TriadProduct Z` (`TriadProductR3`) | `research/git_codex/lead_section10_skeleton/source/Section10Geometry.lean:239` | `cancellationProductTarget_holds` (`lead_h6_cancellation/source/H6CModelFinish.lean:404`) | **CONDITIONALLY INHABITED** (on `TopCertificate Z` + `CancellingPresentation Z`) |
| `H456.LegacyH6.ActionR4 I` | `research/git_codex/lead_h456_migration/source/H456H6.lean:34` | `H5OutputR4.toPortR4` (`H456Gate.lean:96`) | **CONDITIONALLY INHABITED** (on `H5OutputR4` + `Q.cellular` + `hs, hb, hl`) |
| `Section10H6.ExchangedChunk I i` / `ExchangedChunkR4 F i` | `OneChunkTarget.lean:160` / `H456H6.lean:105` | `oneChunkExchangeTarget` (`OneChunkTarget.lean:180`, NO PRODUCER) | **UNKNOWN** |
| `Section10H6.SharedSeams Z` | `research/git_claude/lead_h6_one_chunk/source/OneChunkTarget.lean:41` | NO PRODUCER (consumed by `finiteChunks_of_oneChunk`) | **UNKNOWN** |
| `Section10H6.ChunkSystem U` & `CertifiedChunks I` | `research/git_claude/lead_h6_one_chunk/source/OneChunkTarget.lean:49,206` | NO PRODUCER (needs `oneChunkExchangeTarget`, `cover`, `locallyFinite`) | **UNKNOWN** |
| `Section10H6.Itinerary S` | `research/git_claude/lead_h6_one_chunk/source/OneChunkTarget.lean:82` | NO PRODUCER (consumed by `h6ToH7Target_holds`, `chunkTrajectoryBridgeTarget_holds`) | **UNKNOWN** |

---

## 6. Theorem 5.1 Rows 3–4 (`lead_thm51_rows34`, `lead_thm51_rows34_r2`, `lead_row4_design`)

| Input | Definition (`file:line`) | Intended Producer | Status |
|---|---|---|---|
| `Thm51Rows34.LowNonterminal T m` | `research/git_claude/lead_thm51_rows34/source/R34Row3.lean:225` | `linearTree_lowNonterminal` (`R34Instances.lean:60`), `Row4Design.lowNonterminal` (`R4DAssembly.lean:139`) | **INHABITED** (`linearTree_lowNonterminal`) |
| `PlacementContractR3.CorrectedCalibration` | `research/git_codex/lead_placement_contract_r3/source/PlacementGeometryR3.lean:27` | `PlacementContractR3.correctedCalibration` (`PlacementSuppliersR3.lean`) | **INHABITED** (`PlacementContractR3.correctedCalibration`) |
| `PlacementContractR3.Spines T m` | `research/git_codex/lead_placement_contract_r3/source/CorrectedStageR3.lean:75` | `spinesR3Target_holds` / `SpinesR3Assembly.finiteSpines` | **INHABITED** (`SpinesR3Assembly.finiteSpines`) |
| `PlacementContractR3.SmoothStage T m` | `research/git_codex/lead_placement_contract_r3/source/PlacementGeometryR3.lean:38` | `ParentCollarLead.smoothStageTarget_holds_nov18` (`Nov18SmoothStageClosed.lean:30`) | **INHABITED** (`smoothStageTarget_holds_nov18`) |
| `PlacementContractR3.GeometricTower T m` & `R2.BlockPin G` | `PlacementGeometryR3.lean:48` & `R34Row3R2.lean:18` | `B7A.unaryCanonicalTower` + `unaryCanonicalTower_blockPin` (`B7APinnedUnary.lean:17,24`) | **INHABITED** (`unaryCanonicalTower`, and any `LowNonterminal T m` via `correctedCalibration`, `finiteSpines`, `smoothStageTarget_holds_nov18`) |
| `Thm51Rows34.Row3Output D` | `research/git_claude/lead_thm51_rows34/source/R34Row3.lean:216` | `R2.r2_row3OutputTarget_holds` (`lead_rows34_row3_r2/source/R3v2Transfer.lean:31`) | **INHABITED** (`r2_row3OutputTarget_holds`, for all `LowNonterminal T 2`) |
| `Thm51Rows34.R2.Row3Geometry T` | `research/git_codex/lead_thm51_rows34_r2/source/R34Row3R2.lean:57` | `torusTransverseOnceTarget` (`:74`), `a9Target` (`R4DStatements.lean:89`) | **EMPTY** under `LowNonterminal T 2`: `B4X.row3Geometry_isEmpty_of_lowNonterminal` (`codex/lead_row4_b4b_r16_cx/native/source/B4XNative.lean:61`) |
| `Thm51Rows34.R2.Row3AlgebraicDualOutput R E` | `research/git_codex/lead_thm51_rows34_r2/source/R34Row3R2.lean:80` | `torusCompressionBridgeTarget` (`:93`), `Row3WhitneyDual.toOutput` (`R4DAssembly.lean:105`) | **UNKNOWN** *(T2 risk #1: takes `E : Row3Geometry T`, hence empty for `LowNonterminal T 2`)* |
| `Row4Design.Row3WhitneyDual R E` | `research/git_claude/lead_row4_design/source/R4DStatements.lean:75` | `a9Target` (`:89`) | **UNKNOWN** *(T2 risk #2: takes `E : Row3Geometry T`; also refutes `a9Target`)* |
| `Row4Design.MovedCores E` | `research/git_claude/lead_row4_design/source/R4DStatements.lean:98` | `lemma31MovesTarget` (`:134`) | **UNKNOWN** *(T2 risk #3: takes `E : Row3Geometry Q`, hence empty for `LowNonterminal Q 2`)* |
| `Row4Design.NormalCrossings F` | `research/git_claude/lead_row4_design/source/R4DStatements.lean:59` | GPL / embedded immersions (`R4DStatements.lean:93`, `GPLGlobalStatements.lean:80`) | **INHABITED** (embedded immersions have `count := 0`, e.g. `firstPlaneImmersion`) |
| `Row4Design.WhitneyPaired P W V point` | `research/git_claude/lead_row4_design/source/R4DStatements.lean:39` | `Row4Design.Sanity.planeWhitneyPaired` (`R4DSanity.lean:37`) | **INHABITED** (`planeWhitneyPaired`; actual Row3 pairing blocked by `Row3Geometry`) |
| `Thm51Rows34.InternalTower Q m T n` | `research/git_claude/lead_thm51_rows34/source/R34Row4.lean:40` | `zeroInternal` (`R34Instances.lean:199`); `B7Theorem42Actual.actualPlacement` (conditional on `theorem41Strong`) | **INHABITED** (`zeroInternal` on `zeroTree`; T2: check identity/nonterminal inhabitance) |
| `Row4Design.Reembedding G n` | `research/git_claude/lead_row4_design/source/R4DStatements.lean:154` | `theorem41Strong`..`theorem44Strong` (`:166-182`) | **UNKNOWN** *(T2 check: `Reembedding G m` is trivially inhabited by identity without `Negligible`, while `Negligible` excludes identity per `identity_not_negligible`)* |
| `Row4Design.SubTower G a` | `research/git_claude/lead_row4_design/source/R4DStatements.lean:209` | `subTowerTarget` (`:224`) | **EMPTY** on canonical pinned unary tower: `B7A.not_nonempty_subTower_unaryCanonicalTower` (`B7APinnedUnary.lean:30`), `B7A.not_subTowerTarget` (`:36`). R2 `TopologicalSubTower` **INHABITED** (`B7TopologicalSubTower`) |
| `Row4Design.Graft G P J` | `research/git_claude/lead_row4_design/source/R4DStatements.lean:229` | `graftTarget` (`:236`) | **EMPTY** at depth-0 seam collar: `Row4Design.not_nonempty_graft_of_root_seam` (`B7BExactGraftBoundary.lean:104`). *(T2: check unconditional emptiness for all `G` without `SeamCollar` binder)* |
| `Row4Design.RestrictedTower G` | `research/git_claude/lead_row4_design/source/R4DStatements.lean:254` | `restrictTowerTarget` (`:261`) | **UNKNOWN** *(T2 risk #4 — HIGHEST PRIORITY: `smooth : SmoothEmbedding4 (stageMap Q (Nat.le_succ m))` faces the exact B7a two-face rim-rank obstruction on the parent side of the level-`m` seam!)* |
| `Thm51Rows34.CleanAnnulus I d hd a` & `CleanCollar I d hd` (= `R2.EmbeddedShadowCollar`) | `research/git_claude/lead_thm51_rows34/source/R34Row4.lean:106,117` (`R34Row4R2.lean:19-20`) | `embeddedShadowStrong` (`R4DStatements.lean:265`) | **UNKNOWN** (degenerate `zeroCleanCollar` on `zeroTree`; nonterminal risk: `top_eq` + `clean` on `generatorCircle` vs `distinguishedTorus`) |
| `Thm51Rows34.R2.RootChartsCompatible S charts` | `research/git_codex/lead_thm51_rows34_r2/source/R34Row4R2.lean:167` | `a9Target`, `ImmersedCleanCollar`, `PortCollar` | **UNKNOWN** *(T2 check: boundary/interior chart compatibility)* |
| `Thm51Rows34.R2.ImmersedCleanCollar S I` | `research/git_codex/lead_thm51_rows34_r2/source/R34Row4R2.lean:177` | `collarCorrectionTarget` (`R4DStatements.lean:271`), `cleanCollarStrong` (`:280`) | **UNKNOWN** *(T2 risk #5 — HIGHEST PRIORITY: `torus_immersion` + `torus_regular = univ` into `OrientedCharts FourSpace (Handle Q)` at depth 3!)* |
| `Row4Design.PortCollar S' I' Q p` | `research/git_claude/lead_row4_design/source/R4DStatements.lean:288` | `collarChainStepTarget` (`:343`) | **UNKNOWN** *(T2 risk #6 — HIGHEST PRIORITY: same depth-3 `distinguishedTorus` + `torus_regular = univ` into `OrientedCharts FourSpace (Handle Q')`!)* |
| `Row4Design.CollarChain G w` | `research/git_claude/lead_row4_design/source/R4DStatements.lean:317` | `collarChain_zero` (`R4DAssembly.lean:309`), `collarChainStepTarget` (`:343`) | **UNKNOWN** *(T2 risk #7 — HIGHEST PRIORITY: contains `first_collar : ImmersedCleanCollar G.smoothStage (stage 0).into`!)* |
| `Row4Design.TriangularStage G G₃` | `research/git_claude/lead_row4_design/source/R4DStatements.lean:358` | `triangularStageTarget` (`:378`) | **UNKNOWN** *(takes `G₃ : RestrictedTower (m := 3) G` + `smooth : SmoothEmbedding4 Subtype.val`)* |
| `Row4Design.TerminalTower T m` & `TerminalReembedding G n` | `research/git_claude/lead_row4_design/source/R4DStatements.lean:403,414` | `toTerminal` (`:411`), `terminalRow4Reduction` (`:446`) | **INHABITED** (`toTerminal unaryCanonicalTower`) |
| `GPL.Global.Problem D S T` | `research/git_codex/lead_row4_general_position/source/GPLGlobalStatements.lean:75` | A9 compression windows (NO actual Row3 producer; two-sided normal tube **EMPTY**: `row3NormalTube_isEmpty`, `GPLRow3OutwardTube.lean:63`) | **INHABITED** on model surfaces (consumed by `globalDiskTransversality_holds`); actual Row3 two-sided supplier **EMPTY** |

---

## 7. Placement Contracts (R1/R2/R3/R4) & Threading (`lead_placement_contract*`, `lead_threading_contract`)

| Input | Definition (`file:line`) | Intended Producer | Status |
|---|---|---|---|
| `PlacementContractR3.SBDefiningData T` | `research/git_codex/lead_placement_contract_r3/source/PlacementGeometryR3.lean:54` | `ActualSBDefining.actualSBDefiningDataTarget_holds` (`lead_casson_actual_sb_defining_data/source/ActualSBDefiningData.lean:100`) | **INHABITED** (`actualSBDefiningDataTarget_holds`, for all `NoTerminalVertices T`) |
| `PlacementContractR3.RetainedGeometry D` | `research/git_codex/lead_placement_contract_r3/source/PlacementGeometryR3.lean:95` | NO PRODUCER (over-constrained `regular_eq` at `:108`, D8; proposed R4 `regular = (D.q '' D.limitSet)ᶜ` not yet frozen in integration) | **UNKNOWN** |
| `PlacementContractR3.SourcePlacement G` | `research/git_codex/lead_placement_contract_r3/source/ControlledSBPlacementTargetR3.lean:11` | `sourceTheorem51TargetR3` (`:28`, NO PRODUCER) | **UNKNOWN** |
| `PlacementContractR3.AdmissibleCollar Q cut` | `research/git_codex/lead_placement_contract_r3/source/ControlledSBPlacementTargetR3.lean:38` | `admissibleCollarTarget` (`:49`, NO PRODUCER) | **UNKNOWN** |
| `PlacementContractR3.CollarLift C S` | `research/git_codex/lead_placement_contract_r3/source/ControlledSBPlacementTargetR3.lean:52` | `collarLiftTarget` (`:63`, NO PRODUCER) | **UNKNOWN** |
| `PlacementContractR3.RawStageComparison Q` & `RawCassonComparison D` | `research/git_codex/lead_placement_contract_r3/source/RawComparisonTargetR3.lean:10,17` | `rawStageComparisonTarget`, `rawCassonComparisonTarget` (`:14,21`, NO PRODUCER) | **UNKNOWN** |
| `PlacementContractR2.SBDefiningData T`, `RetainedGeometry D`, `GeometricTower Q m`, `SourcePlacement G`, `SixStageGeometry F`, `RawModelComparison S`, `CollarLift C S` | `PlacementGeometryR2.lean:85,101,116`; `ControlledSBPlacementTargetR2.lean:12,34,49,66` | NO PRODUCER (R2/R3 version drift D17; `RetainedGeometry.regular_eq` at `:109` shares D8) | **UNKNOWN** |
| `PlacementContract.SBDefiningData T` (R1) | `research/git_codex/lead_placement_contract/source/PlacementGeometry.lean:138` | NO PRODUCER (R1/R3 version drift D17; consumed by `BetaPresentation`) | **UNKNOWN** |
| `ThreadingContract.FramedTower N Q` & `ActualFramedTower R S Q` | `ThreadingChartTarget.lean:38` & `ThreadingReturnTarget.lean:22` | H3d `RequestFamily` (NO PRODUCER) | **UNKNOWN** |
| `ThreadingContract.ModelCollarChart F` | `research/git_codex/lead_threading_contract/source/ThreadingChartTarget.lean:63` | NO PRODUCER (consumed by `modelCollarTransportTarget`) | **UNKNOWN** |
| `ThreadingContract.OpenCassonPlacement F X` | `research/git_codex/lead_threading_contract/source/ThreadingChartTarget.lean:73` | `H45.placementOf` (`H45Target.lean:48`) | **CONDITIONALLY INHABITED** (on `PlacementInput ρ`) |
| `ThreadingContract.RelativeOpenStandard P` | `research/git_codex/lead_threading_contract/source/ThreadingChartTarget.lean:96` | `CollarEndpoint.ofCommonQuotient` (`lead_collar_endpoint/source/CollarEndpoint.lean`) | **CONDITIONALLY INHABITED** (on `CommonQuotientInput P Y`) |
| `ThreadingContract.LocalMorseFlow R` & `SameTrackTube R Φ S₀ S₁ P` | `research/git_codex/lead_threading_contract/source/ThreadingReturnTarget.lean:41,59` | H2 `FlowExportR3` / H4 `returnTarget` (NO PRODUCER) | **UNKNOWN** |

---

## 8. Casson Standardness, α/β Association & Shrinking Tool (`lead_actual_alpha_*`, `lead_beta_*`, `lead_joint_association`, `lead_collar_endpoint`, `formal435`)

| Input | Definition (`file:line`) | Intended Producer | Status |
|---|---|---|---|
| `ActualAlphaDesign.CantorTreeCode` & `IsCantorTreeCode T S` | `lead_actual_alpha_design/source/ActualAlphaTreeTarget.lean` (consumed at `ActualAlphaRecognitionTarget.lean:30`) | `treePathDesignOf_holds` (register `R10.A.CODE`) | **INHABITED** (`treePathDesignOf_holds`, for `NoTerminalVertices T`) |
| `IdealDesign.AdmissibleDesign (pathDesignOf S) θ` | `ActualAlphaRecognitionTarget.lean:31` | `idealDiskFamily_holds` (register `R10.I.DISKS`) | **INHABITED** (`idealDiskFamily_holds`) |
| `ActualAlphaDesign.IsAlphaQuotient S θ q` | `lead_actual_alpha_design/source/ActualAlphaRecognitionTarget.lean:20` | `actualAlphaDesignQuotient_holds` / `actualAlphaRecognition_holds` (`R10.A.QUOTIENT`, `R10.A.RECOGNITION`) | **INHABITED** (`actualAlphaDesignQuotient_holds`, `actualAlphaRecognition_holds`) |
| `JointAssociation.OrderedAssociation T` | `research/git_claude/lead_joint_association/source/JointAssociationTarget.lean:17` | `geometricAssociationProducerTarget` (`:114`, NO full producer; finite sanity only) | **UNKNOWN** |
| `JointAssociation.GeometricAssociation O D` | `research/git_claude/lead_joint_association/source/JointAssociationTarget.lean:68` | `geometricAssociationProducerTarget` (`:114`, NO PRODUCER; R2 `SBDefiningData` input) | **UNKNOWN** |
| `JointAssociation.Meeting O D Y`, `BranchBinding G M`, `Meeting.ConsumerBinding P model` | `research/git_claude/lead_joint_association/source/JointMeetingTarget.lean:28,77,99` | `jointAssociationMeetingProducerTarget` (`:112`, NO PRODUCER) | **UNKNOWN** |
| `ActualBetaDesign.BetaPresentation D` | `research/git_claude/lead_beta_design/source/ActualBetaDecomposition.lean:20` | NO PRODUCER (R1 `SBDefiningData` input; consumed by `BetaInteriorGeometry`, `actualBetaRecognitionTarget`, `betaSphereControlTarget`) | **UNKNOWN** |
| `BetaInterior.BetaInteriorGeometry B` | `research/git_codex/lead_beta_interior_conditions/source/BetaIntFieldsTarget.lean:13` | `geometry_of_support_separation` (`:18`, conditional on `IsProperMap B.q` + `Disjoint B.negativeFace B.support`) | **UNKNOWN** |
| `ActualBetaDesign.betaSphereControlTarget` & `betaCollarSeparationTarget` | `research/git_claude/lead_beta_design/source/ActualBetaRecognitionTarget.lean:17,39` | NO PRODUCER (consumed by `actualBetaRecognitionFromControl_holds`) | **UNKNOWN** |
| `BetaSphereBridge.CompactCoreData q U A S T` | `research/git_codex/lead_beta_sphere_bridge/source/BetaSphereBridgeTarget.lean:21` | NO PRODUCER (consumed by `compactCoreBridgeTarget`) | **UNKNOWN** |
| `CollarEndpoint.CommonQuotientInput P Y` | `research/git_codex/lead_collar_endpoint/source/CommonQuotientTarget.lean:29` | `actualAlphaRecognition_holds` + `actualBetaToCommonQuotientTarget` (`ActualBetaCommonQuotientTarget.lean:36`, NO full producer) | **UNKNOWN** |
| `CollarEndpoint.RelativeCollarNormalization P e₀` / `CollarWindow F ρ` | `research/git_codex/lead_collar_endpoint/source/CollarEndpointTarget.lean:23,63` | NO PRODUCER | **UNKNOWN** |
| **Shrinking Tool (Theorem 9.1)**: `Poincare4D.AdmissibleDiagram X Y Z` | `formal435/Poincare4D/AdmissibleDiagram.lean:26` | `AdmissibleDiagram.initial` (consumed by `RelativeSphereShrinking.exists_homeomorph_in_open_relation_fixing_graph`, `RelativeSphereShrinking.lean:129`) | **INHABITED** (`AdmissibleDiagram.initial id`, and any continuous surjective `f : S⁴ → S⁴` with flat nowhere-dense singular values) |
| **Shrinking Tool (Row 9 Countable-Null)**: `f : DiagramSphere → DiagramSphere` with `Continuous f`, `Surjective f`, `∀ δ > 0, (LargeFiberValues f δ).Finite`, `IsNowhereDense (SingularValues f)`, `IsClosed C`, `Disjoint C (SingularValues f)` | `research/parallel_codex/countable_sphere_shrinking/CountableSphereShrinking.lean:72-78` | `betaSphereControlTarget` (OPEN for actual β map); model instances trivial (`f = id, C = univ`) | **INHABITED** on models (`f = id`); actual β-sphere instance **UNKNOWN** (`betaSphereControlTarget` OPEN) |
| **Shrinking Tool (Bing Relative)**: `BingShrinking.ShrinkableRel f A` | `research/git_claude/shrinking/RelativeBing.lean:30` | `shrinkableRel_of_nearHomeomorphismRel` (`:50`); consumed by `nearHomeomorphismRel_of_shrinkableRel` (`:106`) | **INHABITED** (any homeomorphism); actual Casson decomposition producer OPEN |

---

## T2 Priority Queue (Riskiest UNKNOWN Inputs First)

1. **`R2.ImmersedCleanCollar S I`** (`R34Row4R2.lean:177`) — demands `torus_immersion` of depth-3 `distinguishedTorus Q 3 3` with `torus_regular = univ` into `OrientedCharts FourSpace (Handle Q)`. Exact depth-3 analogue of the `Row3Geometry` rim-chart impossibility!
2. **`Row4Design.PortCollar S' I' Q p`** (`R4DStatements.lean:288`) — identical depth-3 `distinguishedTorus` + `torus_regular = univ` into `OrientedCharts FourSpace (Handle Q')`.
3. **`Row4Design.CollarChain G w`** (`R4DStatements.lean:317`) — embeds `first_collar : ImmersedCleanCollar G.smoothStage (stage 0).into`.
4. **`Row4Design.RestrictedTower G`** (`R4DStatements.lean:254`) — demands `SmoothEmbedding4 (stageMap Q (Nat.le_succ m))` into `G.smoothStage`, hitting the B7a two-face rim-rank obstruction on the parent side of a level-`m` seam!
5. **`Row4Design.MovedCores E`**, **`Row4Design.Row3WhitneyDual R E`**, **`R2.Row3AlgebraicDualOutput R E`** (and `a9Target` / `towerNeighbourhoodTarget` / `lemma31MovesTarget` / `lemma31Target` / `torusTransverseOnceTarget` / `row3AlgebraicDualTarget`) — directly inherit emptiness from `Row3Geometry Q` under `LowNonterminal Q 2` (or `G : GeometricTower Q 2`).
6. **`Row4Design.Graft G P J`** (`R4DStatements.lean:229`) — upgrade `not_nonempty_graft_of_root_seam` (which assumed `SeamCollar`) to unconditional `IsEmpty (Graft G P J)` for EVERY `G : GeometricTower Q (m+1)` using the accepted `StageBase`/`SeamCollar` constructor (or direct block boundary), showing `graftPi1Target` and `addendumSevenTarget` are unconditionally vacuous!
7. **`Row4Design.Reembedding G m`** (`R4DStatements.lean:154`) & **`R2.RootChartsCompatible S charts`** (`R34Row4R2.lean:167`) & **`Thm51Rows34.CleanAnnulus`** (`R34Row4.lean:106`) — test inhabitance vs emptiness for actual objects!
