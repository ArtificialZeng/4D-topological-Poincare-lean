# SAME-cap compatible-packet diagnosis

The first absent **recorded canonical-consumer argument** is an `IsolatedDoublePointPacket cap (closedBall 0 1)` for the exact cap selected by the current Ready telescope, followed by `CompatiblePlumbingData` for that same cap and packet. Both existence results are already supplied by compiled generic producers. There is no missing generic packet, CP2 pasting, free-frame, or immersed-thickening theorem to reprove. The remaining bounded bridge is their SAME-witness application and retention in the original ledger.

This distinction matters: the mathematical existence of a same-cap packet already follows directly from the current ledger, while no explicit `Pcap`/`Gcap` pair is stored in `OriginalSupportedWholeImageReady`. No direct same-cap instantiation was found in the inspected active original sources. That negative search is bounded, not a claim about every historical branch.

## Exact consumer and current cap fields

`Poincare4D.ActualCanonicalPlumbingRealization.actualCanonicalPlumbingRealizationTarget` is in `actual_canonical_plumbing_realization/source/CanonicalPlumbingTarget.lean:20`; its actual producer is `actualCanonicalPlumbingRealizationTarget_holds` in `CanonicalPlumbingCore.lean:17`, pinned by `c09e962bcacec7eb942a55341ed7795622d09f98`. Its inputs are smooth d, compact contractible S, `P : IsolatedDoublePointPacket d S`, `G : CompatiblePlumbingData d S P`, and an ambient manifold orientation. The current cap specialization is d=cap and S=closedBall0 1.

The current ledger is `Poincare4D.ActualOriginalSupportedWholeImageSDR.OriginalSupportedWholeImageReady`, `actual_original_supported_whole_image_sdr/source/OriginalWholeImageSDRReadyTarget.lean:65`. Lines 77–84 already supply the SAME cap's smoothness, native rank, target interiority, native self-transversality, no triples, finite self pairs, actual pair involution, and finite double-point images. Its later Q payload retains `BoundarySelfClean cap`, `FullSelfPlumbingOn cap (closedBall 0 1)`, joint finite models and the entire old normal/tube/SDR ledger. No cap is to be reselected to apply the generic producers.

## Actual available suppliers

| Exact existing declaration | Source | Role |
|---|---|---|
| `Poincare4D.OriginalRawGenericWhitneyFilling.finite_isolated_double_point_packet` | `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/original_raw_generic_whitney_filling/source/FiniteIsolatedDoublePoints.lean:15` | Produces the full isolated packet for ANY SAME smooth d and compact S from exactly the finite/transverse/no-triple/involution/interiority fields already in Ready. Successful receipt FiniteIsolatedDoublePoints-002. |
| `Poincare4D.ActualOriginalBoundarySelfCleaning.boundary_clean_pair_interior` | `actual_original_boundary_self_cleaning/source/FixedBoundaryEnrichment.lean:20` | From Ready's BoundarySelfClean, proves both source points of EVERY distinct unit-disk self pair lie in the disk interior. Applies to arbitrary representatives of the just-chosen Pcap; no new source-interiority premise is needed. |
| `Poincare4D.ActualGlobalPlumbingPasting.exact_old_full_raw_target_holds` | `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_global_plumbing_pasting/source/PlumbingPastingUniform.lean:123` | FULL `ActualGlobalPlumbingCompatibility.actualGlobalPlumbingCompatibilityTarget`, via actualAssembledPlumbingTarget_holds at line 118. Successful receipt PlumbingPastingUniform-002. This is the actual nonempty-family global pasting producer, beyond CP1. |
| `Poincare4D.ActualGlobalPlumbingPasting.expanded_original_raw_plumbing_consumer` and `exact_original_compatibility_consumer` | same scope, `PlumbingPastingFinalConsumers.lean:25` and `:37` | Explicit expanded full signature and exact old FULL Prop. Successful FinalConsumers-001. |
| `Poincare4D.ActualGlobalPlumbingCompatibility.actualPlumbingJetTarget_holds` | `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_global_plumbing_compatibility/source/GlobalPlumbingMain.lean:18` | CP1 only. Its absence of full matching is NOT a missing CP2 proof: the preceding PastingUniform producer closes CP2. |

Instantiate the first producer at THAT cap using Ready fields and compactness of the unit closed disk. For each Pcap representative, its self-pair property and boundary_clean_pair_interior give hcenters. Unit closed disks are contractible; Ready supplies the rank/interiority/smoothness required by the full raw compatibility producer. It returns Gcap for THAT cap and THAT Pcap. This is theorem composition, not new geometry.

The current Ready environment already resolves FiniteIsolatedDoublePoints, PlumbingPastingUniform and PlumbingPastingFinalConsumers to these successful objects. It does not presently resolve CanonicalPlumbingCore or FrameThickeningMain; a later adapter must add the validated unique producer directories when importing them. That is an import/provider action, not a missing mathematical theorem.

## Already present frame/thickening and what remains distinct

`D.capFamily : FullDiskNormalFamily cap (closedBall 0 1)` is already a WHOLE-disk normal family, not merely a residual frame. Its exact declaration in `actual_original_residual_normal_tubes/source/ResidualNormalTubeTarget.lean:29` includes the smooth quotient frame, full zero jet, smooth physical H and full native rank on a positive whole-disk neighborhood. `D.capTube` adds actual residual embedding evidence.

The generic `actualImmersedNormalThickeningFinal` is also compiled. `Poincare4D.ActualFrameFromThickening.actualFrameFromThickeningTarget_holds` is already proved in the external `actual_frame_from_thickening/source/FrameThickeningMain.lean:15`, successful Main-002; it reconstructs the actual derivative columns from a given thickening. Neither needs redoing.

The full compatibility producer may choose a new free frame and a new global H while retaining the literal cap. It does NOT state `Gcap.H = D.capFamily.H`, equality with the existing Jc.capSelf normal-form charts, a prescribed Whitney section, an integer/Kirby framing, or a relative marked-block comparison. Those equalities must not be silently added to the shallow bridge. Ambient orientation for the exact ieSet instance, canonical realized-cut containment in the retained SDR neighborhood, and the later full marked quotient/model comparison remain separate consumers; this packet/G diagnosis does not claim they have been supplied.

NEXT_CONTRACT.md gives the exact bounded prospective assembly contract. It is a report proposal only, with no Lean source, frozen type, compile or new proof. EVIDENCE.json rehashes eight existing successful source/object/snapshot/log receipts. All other scopes were read-only; no WIP or staged file was changed.
