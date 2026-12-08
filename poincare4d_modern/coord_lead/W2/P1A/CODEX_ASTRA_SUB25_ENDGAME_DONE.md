# Astra25 endgame handoff

Verified 2026-12-08 01:40 UTC.

## Enriched Euclidean separator, capped transfers and same-body exit

The requested positive-genus Case-A body with both children, `CdxUltra25BInnerCandidateFactory`, and `CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCoreEntryPred` remain open. The new Euclidean instance has genuine selected A and B self-crossings. Its B partner excludes a selected wide Case-A body for this choice of generic family and selection. Other choices remain available to the existential factory.

### What the Euclidean construction supplies

At each control radius the input is `a4WitnessDETInput`. The proof chooses one prepared output, probe, Stage-1 handoff, enriched separator, generic family and selection. The receiving Stage-1 surface has genus at least two. There are distinct occupied A and B indices on the same parallel handle. Each selected partner is on its own source branch, both branch core obstacles are inhabited, and the entire selected index type is finite. A local construction deliberately introduces the transverse self-pairs in the generic cap family; the separate forced parallel handle comes from a collision of Whitney-core parameters. The proof of finiteness uses the unique Whitney label of this input and finiteness over the partner label.

Two families of embedded punctured transverse tori are reserved on that same data. All full donor tori avoid every selected crossing value. A cap on each of the two basis curves of each thinned donor has finite double points and the stated top-cap properties. Its full framing misses Stage 1, every crossing mark and every other full donor. Its open framing misses its own thinned body. The top caps may meet one another. On each occupied donor a receiving collar of positive angular width clears the full framings of **all** top caps, including its own two. Its initial normal width can be any prescribed value in `(0,1]`. Its two face equations hold for every attaching parameter and either reflection choice. The proof separates the outer chord rim from the cap interiors and attaching maps, then uses compactness to retain that separation on the closed collar.

On these same donors, `cdxAstra25_euclidean_occupied_capped_transfers` has two exterior-annulus conclusions. One preserves the complete original closed generic cores and prescribes both core circles. The other takes a normal reflection and strictly positive upper width for each tube, prescribes both faces for every `q : attachingRegion`, and protects the original cores up to their individual collar cutoffs, including all selected crossings. Each conclusion supplies pairwise disjoint exterior annuli in the receiving neighborhoods, a positive common clearance from the indicated obstacles, and pairwise disjoint open rooms surrounding the original crossings. The closed rooms miss all full donors, all full top framings and the entire chosen annulus family. The full-dimensional exterior theorem uses trimmed cores because the attaching rim of an original generic cap lies on its own parallel torus, as proved by `cdxAstra25_generic_rim_on_parallel_torus`. The two conclusions can choose different annuli and rooms.

For every marked self-crossing and either assigned donor bank, one can transfer the core to its assigned pole. The transfer retains the original boundary framing, and exactly deletes the marked crossing from the intersection between the changed source patch and the retained part. Its regular source annulus lies inside that mark's room and can have arbitrarily small positive normal width. Each transfer compares against the same original generic family. The theorem does not assert that the modified disks collectively form an embedded family. Moreover the new central point belongs to the Stage-1 thickening and hence to `s2bZopen`.

### Scope of the obstruction and the missing junctions

The six tests in `CdxUltra25B_03C` use `extra05_r1WhitRadius` for the entire cap framing. The support of a local surgery measured from a marked parameter does not imply support in `‖u‖ < 1/2` measured from the original disk center. The per-branch core obstacle is the union of `v5cStage1ExtObstacle S1 x.1` and, over all labels, the A zero-sections and exact B dual cores. Each exact B dual core contains the B zero-section and the exact neck/slab. Nonzero normal coordinate in the B framing distinguishes points in a single embedded chart. It supplies no global injectivity across different sheets of an immersed disk. The compiled `caseASep_exists_embedded_B_sep_of_clean_MB1` asks explicitly for collective B-core injectivity, B/A separation and inner-to-outer clearance.

`cdxAstra25_euclidean_caseA_source_displacement` gives a quantitative constraint. For disjoint open patches around the two source parameters of the actual transverse B self-hit, a positive displacement on at least one patch is necessary for every all-Case-A reconstruction on that handoff, including a reconstruction using a different separator. The threshold is relative to the displayed generic family. Neither this estimate nor the forced B partner rules out candidates far from that family.

BKKPR, *The Disc Embedding Theorem*, Proposition 16.2 (printed pp. 254–256), separates the old caps from the Stage-1 caps in Figs. 16.10–16.11. The self-hit realized here is internal to the Stage-1 cap family and belongs to the push-down and transfer step of Fig. 16.12. Intersections among the resulting top caps are allowed. Fig. 16.13 subsequently requires separation from the old caps. The completed controlled splice from each cut source, via the exterior tube, into a capped transverse body remains open. In the framed tube construction the pole-side face has normal circle radius `R_hi > 1` in the retained-base chart. The available receiver has an inner chord face of radius `c < 1/4` in the donor chart. The center equality at the pole imposes no equality of these full faces. A chart transition, framed matching for all attaching parameters, and clearance for the joined body are needed. These numerical radii are measured in different coordinates.

On an independently supplied Case-A selection, `cdxAstra25_same_body_descent_predecessor` starts with one fixed `D, CA`. Its sphere-side `A` meets `J`, and a new positive-width annulus `T` meets the narrowed exit `E` for every attaching parameter. The outer boundary of `E` is the literal ChildB boundary of this body. The open part of `T` misses `E` and its full image clears the ChildA and sphere-side pieces. A framed connector from `J.outer` to `T.inner` is still needed by this construction. The previously compiled `cdxAstra25_selectedV2_iff_no_punctures` prevents applying the V2 ChildA constructor at an actual puncture. The donor top caps in the Euclidean theorem attach to `sub25BInj_thinDonorBoundary`. A `CdxUltra25WideCoreEntryCap` requires the actual wide basis boundary and clearance from the chosen branch bodies. Those fields are not supplied by donor capping.

### Build and integrity

All owned targets were checked with the required single-target `lean_slot_exec.sh` queue and Lean 4.35.0. The table gives suffixes after `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_`. Each owned target has a successful build, zero target warnings and errors, fewer than 600 source lines, and zero whole-word matches for the nine prohibited tokens. The following target traces give the exact theorem names and transitive axiom sets. `Poincare4DModern/Final/Poincare4DTopological.lean` retains SHA256 `cc2d50a6e69551b002c8cd09a0a47b04012f310d03e3f06d74c9ac035b059d1c`; the frozen endpoint and invariant received no source edits.

| Module suffix | Lines | Source SHA256 | Compiled .olean SHA256 |
| --- | ---: | --- | --- |
| `CdxAstra25_PositiveInputAudit4D` | 120 | `49cf212bf33f2a294c8abd5d34c28c8396a236038c454829037a07587558ac40` | `c341458cba396e43474ae4175f103125cfe3fc7b84ea21664d08d6e712dbca6a` |
| `CdxAstra25_ProtectedExitDescent4D` | 218 | `eb2f5d1dbfe41e2836065177fbeb5d069a489ab2af4d219bfdae27eeff1cf2ff` | `480cae876d39613971af263d84c59f81463e65bd0572dfe7157c9c65c5b0e4a2` |
| `CdxAstra25_ControlledTransfer4D` | 264 | `4fc645b2a11651cb0f6906fb54aa121d29c255730c76fcba12fa6740e69aa628` | `8a4a2e6671b8f1a7c531b0cfd59c1c896f2050ff62680750d131ca70740193b7` |
| `CdxAstra25_CappedTransferRim4D` | 115 | `2ca341efb0faef33da3ff3cc5a73bddf47896bcda2cb2557cac23b5206d6cd40` | `76ba99748478c0f978956eca3701508fd6d30d3059fb1e89a2d5ab3e0ca5e83b` |
| `CdxAstra25_CappedCrossingDonors4D` | 172 | `962aebd2e2e66b132e21591344f26a40b44febba0fd057db58e65ad9cbd7ead5` | `64f8803efdb2897a07c9d183f8b2b652f974229ac9512d13ab0d5c306a7dc710` |
| `CdxAstra25_CappedExteriorAnnuli4D` | 140 | `5a3eee50d096266b28a75d6056cc3f87cabb0639232a9186497111f6c442caa8` | `6f2c7ce786e06e335a3db34bb36b62c3d708871d174c2455a4b892b342f0e310` |
| `CdxAstra25_CappedFramedExterior4D` | 165 | `eb09b6f67ab623028531ca83d8322f35e1a938b43723354c93c6c6b1beda27b2` | `a79b050ae7f269ef48e52218fc08da5c5ca2f26be749f022880e32d6d04940db` |
| `CdxAstra25_EuclideanCappedTransfers4D` | 102 | `00caaf8d69bc60ffb6396fd4eee3fdd122078b2982b3db2aa0b27bab78409272` | `fe9c1347af0ea5c715e65ee09279b2018e5bcf632d49e105d7a04a3bf809dc79` |
| `CdxAstra25_EuclideanCappedRooms4D` | 158 | `51bf0414252f088617dc55e99bbacca8a8fbad37430b7c3e5cdfec0676347f94` | `d0bd7b7d566b4a8237ddae6be16040abc9b1dd29baf286a39d61124e7e62e1f3` |
| `CdxAstra25_CappedReceivingCollar4D` | 191 | `c57cad9a7c5a523c80111834d146acb4f7673b550d4e95ab6de2d84e381e4583` | `fa8225f049983e3da90b80d36dff422a1fc9462c1de9f423be16a4648bc8effb` |

#### Verbatim owned-target output

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositiveInputAudit4D.lean:118:0: 'Poincare4DModern.Core.cdxAstra25_transverse_self_displacement_on_patches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositiveInputAudit4D.lean:119:0: 'Poincare4DModern.Core.cdxAstra25_euclidean_caseA_source_displacement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ProtectedExitDescent4D.lean:116:0: 'Poincare4DModern.Core.cdxAstra25_regular_predecessor_at_inner_face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ProtectedExitDescent4D.lean:216:0: 'Poincare4DModern.Core.cdxAstra25_same_body_descent_predecessor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ControlledTransfer4D.lean:261:0: 'Poincare4DModern.Core.cdxAstra25_euclidean_protected_transfer_sources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ControlledTransfer4D.lean:262:0: 'Poincare4DModern.Core.cdxAstra25_full_donors_off_all_sources' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ControlledTransfer4D.lean:263:0: 'Poincare4DModern.Core.cdxAstra25_source_charts_off_entire_donor_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedTransferRim4D.lean:113:0: 'Poincare4DModern.Core.CdxAstra25CappedSelfTransfer' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedTransferRim4D.lean:114:0: 'Poincare4DModern.Core.cdxAstra25_capped_self_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedCrossingDonors4D.lean:171:0: 'Poincare4DModern.Core.cdxAstra25_cap_selected_donors_off_crossings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedExteriorAnnuli4D.lean:113:0: 'Poincare4DModern.Core.cdxAstra25_exterior_annuli_of_capped_donors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedExteriorAnnuli4D.lean:139:0: 'Poincare4DModern.Core.cdxAstra25_capped_donors_with_exterior_annuli' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedFramedExterior4D.lean:163:0: 'Poincare4DModern.Core.cdxAstra25_generic_rim_on_parallel_torus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedFramedExterior4D.lean:164:0: 'Poincare4DModern.Core.cdxAstra25_framed_annuli_of_capped_donors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EuclideanCappedTransfers4D.lean:101:0: 'Poincare4DModern.Core.cdxAstra25_euclidean_finite_enriched_crossings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EuclideanCappedRooms4D.lean:91:0: 'Poincare4DModern.Core.cdxAstra25_rooms_for_capped_transfers' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EuclideanCappedRooms4D.lean:101:0: 'Poincare4DModern.Core.cdxAstra25_marked_handle_excludes_selected_body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EuclideanCappedRooms4D.lean:157:0: 'Poincare4DModern.Core.cdxAstra25_euclidean_occupied_capped_transfers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CappedReceivingCollar4D.lean:190:0: 'Poincare4DModern.Core.cdxAstra25_capped_receiving_collar' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### Read-only dependency checks

The previously pending narrow-threshold and two-sided donor-cap producers now have compiled receipts. The first attempt at `SwM1Donor_03` failed on the cap-boundary equality orientation and the namespace of the compact full-torus lemma. A subsequent sibling version compiled. The retained traces below refer to the current artifacts. The `SwPosGenus_01` dependency emits three unused-variable warnings at lines 683–684. All ten owned modules have warning-free target traces.

The read-only diagnostic build of `Cdx25P1_57_MeridianCorridorReserve4D` at SHA256 `61f267fb58331d76563aa2f24e252b04538e92d5e5e70b48f04158f66dec8385` returned exit 1. The messages were `dsimp made no progress` at 1416 and `Unknown constant Set.disjoint_empty_left` at 1428. The proposed `Cdx25P1_58` consumer also takes the all-Case-A selection as input. A consumer of that assumption would still require a legal positive upstream selection.

| Module suffix | Lines | Source SHA256 | Compiled .olean SHA256 |
| --- | ---: | --- | --- |
| `SwM1Donor_01B_Narrow512HalfThresholds4D` | 455 | `f507d6fc5a4f60926f91bee541d7a6d57e9192355fe1f2d74e2628b32dab8d0f` | `1e1c4c46e30db3c8fd9574aacc93898071251dfa722890fcf9b22fca31deb390` |
| `SwM1Donor_01_ReservedDonorBridge4D` | 468 | `3dfa5c10c77bf3207d94a6d16ae32ba733d22cab111a8b78043a293fba6aab66` | `7408d5ab024ad45a0f0c1cc71f86b4aec1a6d484c017e26339fb7e4ab7bd4781` |
| `SwM1Donor_03_TwoDonorBankTopCapsAndBodies4D` | 604 | `d5fb6a3d50427871b3b8f08495280a1d33623326ec488d55e99925d85653730f` | `db8365ee2df899c70a8cb5974be4fdd646102116cfd729cf62ae69fdb3834731` |
| `SwPosGenus_01_DonorCapAndDoublePts4D` | 1057 | `bef902524d7add21b5927b59a5eff66fc417096f400b6825906d1743a155822a` | `4e7b6ae31c190756da8fd4b47031e4b9771a6902c2acad97cff2c95ed96264f5` |
| `SwPosGenus_02_TwoDonorEnrichedTopCaps4D` | 373 | `b1e5127a3ce45a101d4f9c44f3e0e24511fa47a2850113d8801bb030ce5a2bc2` | `b5c39cbca993f08e878fedd8b34452299ae0d7bbe3fb22a02ac694763946ea78` |
| `SwPosGenus_03_FramedTwoBankDonorClosure4D` | 232 | `c875bee9b1afb56c5fb68951e1cfd3bd60e8eb62b9db8ae0687a2a3065f818cf` | `ecafe8c79ea3f3bf0dcfecbd1a0023b7e341d4c10e627d2fd0f3a7a20e9e27b6` |

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_01B_Narrow512HalfThresholds4D.lean:448:0: 'Poincare4DModern.Core.swM1Donor_parSubCap_framing_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_01B_Narrow512HalfThresholds4D.lean:449:0: 'Poincare4DModern.Core.swM1Donor_parSubCap_injOn_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_01B_Narrow512HalfThresholds4D.lean:450:0: 'Poincare4DModern.Core.swM1Donor_parSubCap_dp_inner_and_fin' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_01B_Narrow512HalfThresholds4D.lean:451:0: 'Poincare4DModern.Core.swM1Donor_MB_par_outer_clear_neckSlab' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_01B_Narrow512HalfThresholds4D.lean:452:0: 'Poincare4DModern.Core.swM1Donor_MA_par_outer_clear_neckSlab' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_01B_Narrow512HalfThresholds4D.lean:453:0: 'Poincare4DModern.Core.swM1Donor_M1_half_offset_thresholds_narrowC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_01_ReservedDonorBridge4D.lean:462:0: 'Poincare4DModern.Core.swM1Donor_exists_reservedDonor_topCaps_bothSides_of_Zext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_01_ReservedDonorBridge4D.lean:463:0: 'Poincare4DModern.Core.swM1Donor_exists_reservedDonor_topCaps_bothSides_v3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_01_ReservedDonorBridge4D.lean:464:0: 'Poincare4DModern.Core.swM1Donor_adaptive_actual_selected_hit_transfers_with_v3_topCaps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_01_ReservedDonorBridge4D.lean:465:0: 'Poincare4DModern.Core.swM1Donor_uncond_supply_with_bothSides_donor_topCaps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_01_ReservedDonorBridge4D.lean:466:0: 'Poincare4DModern.Core.swM1Donor_hP1A_v3_of_halfwayAngularSub25_with_extra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_03_TwoDonorBankTopCapsAndBodies4D.lean:597:0: 'Poincare4DModern.Core.swM1Donor_staticObs_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_03_TwoDonorBankTopCapsAndBodies4D.lean:598:0: 'Poincare4DModern.Core.swM1Donor_s2bLocalFillGropeUnion_sub_staticObs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_03_TwoDonorBankTopCapsAndBodies4D.lean:599:0: 'Poincare4DModern.Core.swM1Donor_M1_clear_staticObs' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_03_TwoDonorBankTopCapsAndBodies4D.lean:600:0: 'Poincare4DModern.Core.swM1Donor_donor_disj_staticObs' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_03_TwoDonorBankTopCapsAndBodies4D.lean:601:0: 'Poincare4DModern.Core.swM1Donor_exists_reservedDonor_topCaps_clear_bodies_and_otherDonors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwM1Donor_03_TwoDonorBankTopCapsAndBodies4D.lean:602:0: 'Poincare4DModern.Core.swM1Donor_twoDonorBank_full_with_exteriorTubes_topCaps_and_hTorClear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwPosGenus_01_DonorCapAndDoublePts4D.lean:1052:0: 'Poincare4DModern.Core.swPosGenus_M1_half_offset_thresholds_clear_bodies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwPosGenus_01_DonorCapAndDoublePts4D.lean:1053:0: 'Poincare4DModern.Core.swPosGenus_exists_reservedDonor_topCaps_clear_bodies_v3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwPosGenus_01_DonorCapAndDoublePts4D.lean:1054:0: 'Poincare4DModern.Core.swPosGenus_family_reservedDonor_topCaps_clear_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwPosGenus_01_DonorCapAndDoublePts4D.lean:1055:0: 'Poincare4DModern.Core.swPosGenus_round1V2_of_carrier_resolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwPosGenus_02_TwoDonorEnrichedTopCaps4D.lean:371:0: 'Poincare4DModern.Core.swPosGenus02_twoDonorBanks_topCaps_and_disjoint_exteriorTubes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwPosGenus_03_FramedTwoBankDonorClosure4D.lean:230:0: 'Poincare4DModern.Core.swPosGenus03_framed_twoDonorBanks_topCaps_receiving_and_exteriorTubes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

---

## Earlier handoff

Verified 2026-12-08 01:10 UTC.

## Actual A and B punctures on a legal Euclidean separator

**A single legal upstream input now realizes a parallel handle with two distinct selected punctures on the same separator. The positive-genus wide body with both complete child caps, the inner candidate factory and the joint restore choice remain open.**

For every input control radius, `cdxAstra25_euclidean_legal_selected_self_pairs` starts from `a4WitnessDETInput`. It constructs protected Stage 3, outward caps, a probe, a Stage-1 handoff, and a literal `Extra05Round1SeparatedCapsV2` on that handoff using the compiled `sub24Prot_exists_monotone_S1_and_sep_avoiding`. Both clearance statements hold on the same handoff, including the angular region reserved for transverse surface copies. The receiving surface has genus at least two. A single generic cap family on the original open and core obstacles realizes an A self-crossing and a B self-crossing over one specified parallel handle. Both branches have nonempty core obstacles. Every legal puncture selection pairs the two preimages of each marked crossing. The proof chooses an actual selection and its two punctures after inserting the marked crossings into the generic family.

`cdxAstra25_real_fixed_family_wide_plan_obstruction` proves that every selection of this generic family precludes `CdxUltra25WideGlobalPlanGen` for every choice of the two control radii, Voronoi data and width. The theorem also supplies native Voronoi data. The obstruction follows from the forced B partner and the wide plan’s all-A property. Its scope is the particular family constructed on this separator. Choosing a different family or separator is still available in the joint factory.

### Controlled push-down on these actual punctures

`cdxAstra25_euclidean_reserved_self_transfers` chooses one separator, one generic family, one selection and a family of embedded punctured transverse tori for that selection. The two marked punctures have distinct, occupied, disjoint donor bodies. Each full donor torus also misses its assigned original crossing. At a fixed label, a point in one positive-offset torus cannot belong to any torus with offset below half that value. Finite partner fibers give simultaneous cutoffs for all marked points. Every donor body clears the Stage-1 thickenings. The full torus has a transverse pole on the retained sheet outside every closed excision disk. Shrinking the offsets below any prescribed positive cutoff is also possible. The theorem gives an individual transferred four-dimensional disk framing for each marked self-crossing, measured against the same original family.

For each disk, the chosen point reaches its own assigned pole in a room of diameter controlled by `extra05E_r1BodyRadius`. In the split between the changed source patch and the retained part, the core intersection set loses exactly the marked physical crossing. Intersections with other original cap cores are preserved, as is avoidance of the separated A core and exact B dual cores. The retained rim has positive normal width, full-framing injectivity and clearance from the open obstacle, the branch core obstacle and every foreign parallel core. The source and donor rims are both regular framed annuli, with exact boundary parameterizations. Their full closed images are disjoint. The donor side clears every Stage-1 thickening and the old cap boundary wall. Its inner and outer faces have donor chord radii `c` and `1/4`, respectively. The source side uses the actual transferred framing on its own disk. The inner source mark on the moved disk lies in the receiving Stage-1 thickening and hence in `s2bZopen`. An exterior framed annulus joining the two rims, with obstacle clearance and compatible simultaneous surgery, is still needed. The cut bounds the support radius around the marked puncture. The separate bound `‖u‖ < 1/2` in the inner-candidate interface uses the origin of the original disk.

The compiled `SwM1Donor_01A_EnrichedSepSupply4D` separately supplies an enriched separator. At final verification the split threshold producer `SwM1Donor_01B_Narrow512HalfThresholds4D` and the two-sided top-cap producer `SwM1Donor_01_ReservedDonorBridge4D` had no current compiled receipts. The completed Euclidean theorem ends at the two regular rims. It supplies neither a joint surgery nor the two top caps on a selected wide body.

### ChildA and the two ChildB ends on a supplied Case-A selection

`cdxAstra25_selectedV2_iff_no_punctures` excludes the old `R2BSub25ChildAShellSpecV2` on a selected wide body with a puncture. The `R2B_09C` constructor therefore cannot supply the proposed positive-genus ChildA witness from that certificate.

`cdxAstra25_positive_protected_meridian_seams` starts with a separated Stage-1 handoff, its clearance and radius bounds, a generic corridor family, an all-Case-A selection and an A-branch label. It **derives** a puncture `p`, a body `D`, a handle `j` realizing that exact puncture, and a single ChildA family `CA`. If the original selection is empty, the proof inserts a balanced pair of local self-intersections in the A disk and verifies the full generic-family fields against the original obstacles. In that case every new source and partner lies on that one A branch.

For every handle on that same `D`, the cap over the wide A basis has exactly the full framing of `CA.CA` after the boundary cast. Its open framing clears the full direct-child carrier, and it satisfies the finite double-point and top-cap conditions. The ChildB construction provides three regular annuli on a single punctured sphere. The first matches the sphere, the second matches the first for every normal parameter and ends on a seam-centered torus frame, and the third departs from the literal wide B boundary. The shell departure misses all of `CA` and both sphere-side pieces. The source theorem gives the exact diameter and obstacle statements for each piece. A framed annulus joining the second piece to the departure, with clearance from the rest of the receiving Stage-1 thickening, remains to be constructed. Equality of the source and partner labels does not identify those two framed faces.

### What the explicit two-disc input tests

`cdxAstra25_two_disc_unique_Whitney_base` proves that the Whitney label type is inhabited and subsingleton whenever the two prepared disc cores equal the explicit witness discs. Every Whitney-pair collar contains the same positive physical intersection of those discs. Pairwise collar disjointness forces the labels to coincide. Consequently the second leg of the partner-ray push-down lies in the moving branch’s own Stage-1 thickening, even when the two branch labels differ. This obstructs using that ray directly as an obstacle-clear ChildB annulus.

`cdxAstra25_euclidean_rebanded_whitney_room` gives a protected ambient ball and a parameter disk below an actual prepared band. `cdxAstra25_actual_whitney_core_insertion` inserts two distinct physical transverse double points into a smooth, everywhere-immersed zero section in that ball and preserves the old map outside the disk. The Euclidean model separately classifies all its crossings and proves their opposite signs. The ambient insertion theorem asserts transversality at both marked hits. `cdxAstra25_euclidean_framed_whitney_hit` supplies a regular four-dimensional disk framing with an actual new hit and the original outer framing and diameter. Those two theorems have different witnesses.

`cdxAstra25_concrete_protected_whitney_hit` installs a genuine self-hit in a prepared Stage-3 output using the compiled relative Whitney replacement. The three protected body and quarter-chart properties survive on the original domains, and the hit misses every protected torus carrier. The original replacement on an unchanged cutoff is rigid: its inner germ and outer framing together fix the entire core. Thus at equal protected cutoffs it cannot create a hit on a previously embedded core. This is an obstruction to that particular replacement interface.

**The cutoff is restored by a change of coordinates on the whole disk.** `cdxAstra25_protected_positive_prepared` constructs a prepared output at every control scale on the explicit Euclidean input, with literal `Sub24ProtStage3Extra`, the prescribed two `F'` cores and both `G'` cores. The cutoff is exactly `7/16`. The unique Whitney label has two distinct parameters with the same image, outside every closed torus carrier. Every Stage-1 handoff on that very output must contain a parallel torus at one of those parameters. The proof transports the two protected domain disks, the precise quarter-chart formula and its inverse, every normal parameter in the band, the private hit and all the generic-position data. A separate compactness result, `cdxAstra25_exists_lower_Whitney_band`, shows how far the original band can be lowered on an embedded core while keeping the normal width and a prescribed lower bound.

`cdxAstra25_concrete_protected_parallel_S1` chooses an actual ClosedLoc Stage-1 handoff on that input. Two distinct puncture labels are centered at the two preimages, the associated Stage-1 puncture count is at least two, and one attachment is a parallel torus. The same handoff carries the selected contraction spheres, their normal-fiber clearance, and controlled raw lens fillings from Passes 0 and 1. A positive-radius closed Euclidean ball about the collision misses every selected contraction-sphere core and every closed torus carrier. The sphere clearance in this theorem belongs to its own Stage-1 choice. The literal separator used for the two actual Stage-2 punctures is chosen from the protected prepared output with the angular reserve.

### Intersection classification and unresolved gates

In Proposition 16.2 the intersections between the old and primed cap families must be separated. The intersections within the primed family, including B–B and self-hits, are pushed into the base and transferred to parallel copies of embedded transverse surfaces. The resulting top caps may intersect. The explicit Whitney collision forces a Stage-1 parallel torus. The separated example supplies subsequent Stage-2 punctures. A positive handle on the selected wide body additionally requires a compatible body plan. The compiled six-test definition requires the full framing diameter at `extra05_r1WhitRadius η_fill`. The outer agreement uses all normal parameters, and the avoidance and two injectivity tests act on the zero sections. A nonzero normal parameter avoids the zero section locally where the framing is injective. The separated B disk is immersed, and its fields do not assert global self-injectivity or disjointness between the shifted disks. Thus the proposed normal shifts of `sep.M_B1` do not discharge the inner tests. The inner-candidate factory, the full ChildB meridian, the selected joint restore choice and the frozen Round-1 handoff are all open. The quantifier in `CdxUltra25BInnerCandidateFactory` allows a new separator. No topological counterexample to that quantified statement is established here. [BKKPR, Chapter 16, Proposition 16.2, Figures 16.10–16.13](https://doi.org/10.1093/oso/9780198841319.003.0016)


## Build receipts for the current run

The named targets were checked with the required slot wrapper and Lean 4.35.0. The final Lake traces record 22 modules, 58 printed declarations, zero target warnings and zero target errors. Every source passes the 600-line limit and the banned-token scan. The frozen root source SHA-256 at verification was `cc2d50a6e69551b002c8cd09a0a47b04012f310d03e3f06d74c9ac035b059d1c`.

| Module | Lines | Printed declarations | Source SHA-256 | Compiled .olean SHA-256 |
| --- | ---: | ---: | --- | --- |
| [ActualInput4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ActualInput4D.lean) | 269 | 2 | `e22543b2a5ab56dc664b560b40fd90edea365c75907eee0cfb236b339576ad1a` | `cf7b99dc9b62fb9f99974ace2127d3f7e7e51179f4b36ffbd418fb0b05a751a8` |
| [BalancedWhitneyModel4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_BalancedWhitneyModel4D.lean) | 146 | 6 | `3ab3b269fe7466fe50558e41878b570e0edd87a8bb7171da28fd96c6fab4d918` | `d60edad47a8d1dc2d724f00325faa83368db5629bb848645c8cd2920acaa1e5b` |
| [DonorAvoidMarkedPoints4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_DonorAvoidMarkedPoints4D.lean) | 113 | 4 | `7ea0317bfc7f2dbad5a072587df2622eba1d8ffcc5b3de2e7e4ac8dccdae5b21` | `b94238086a5bfb144c6004805dad0fac0715556c39c380cd6cfbdeddd24fe941` |
| [EuclideanReservedTransfers4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EuclideanReservedTransfers4D.lean) | 181 | 2 | `02af1e2a01504ec1022da311ef6e3bad96bb35231b7e07c93aee2022a685065e` | `6380f4c34c4683b52828c083a3a5d414ef04263e041bc12846d57e1eeca3c877` |
| [EuclideanSelectedSelfPairs4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EuclideanSelectedSelfPairs4D.lean) | 95 | 1 | `b780a6fbb8ba4cc4499777e285b09f5c0d20545b96ea1d504f49c0c022fcc065` | `10f88c746108cce7fc88f31b5e23dc5a20d9c4b75db5c1d42361d0730bb1ee06` |
| [FramedSelfRim4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_FramedSelfRim4D.lean) | 92 | 1 | `ae8af67d63640e13018845cf96707297e36966ecfaf1ec1536db869c0b28717e` | `01c67fae7eb133bd70e7a3742481a4ac8624f50fee1de88900b4b15c75e9f2be` |
| [LowerWhitneyBand4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_LowerWhitneyBand4D.lean) | 147 | 2 | `4da67c89ffa37cd3bfd2c116de57a95adbb564a4b38d1c3e105e571307d9fb8d` | `cb608bbaec0e2e4ddb50f0d49d061f226dda6747a7f01a217bd5c600b1fe3f11` |
| [NormalizedPrepared4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_NormalizedPrepared4D.lean) | 199 | 2 | `cff90c8a8b02b2413a44cebe4bccae2b463d59a859a3fbfe74edd2af767c96fd` | `80d8ae53e83165e676b4173d9fbc6b8eebd57219978b7f78795d4959c52178c5` |
| [PositiveProtectedSeam4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositiveProtectedSeam4D.lean) | 134 | 1 | `8e0ffdc676297672498bfbc4a09e8ef20419c9984eae4f9b8496163a29dddb0d` | `051d5b842e18a8e8dade4914f26c7e5c59b1ed23275f30794b3d89dee212c785` |
| [ProtectedBandTransport4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ProtectedBandTransport4D.lean) | 167 | 5 | `690a9b03cd54ab63fcdc84947944ddb07556ed1a31b73c518926a627ce1c997d` | `0063a8b9a19578d682f488cf514eaf100f5340172e0510a2f96ed3504d2d8381` |
| [ProtectedPositiveUpstream4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ProtectedPositiveUpstream4D.lean) | 162 | 2 | `5d572280f09695453bb5c0b7fbdffbe96262ca85ef9c205b46d3dae8cd8ece20` | `2e2b0fa574d21f4c4f7f6ae275ece5f515d5fd06bd375fcd37d8bc66d8f39898` |
| [ProtectedWhitneyCharts4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ProtectedWhitneyCharts4D.lean) | 139 | 3 | `517be403b1d562c3aa5b16bd883c5541becefd070457a59a01395ccb480bbeb4` | `99f8a22e2d563ca4de35f5fce4f065e09dc18874cc7d2bdd6ef3e579546ab2fb` |
| [RealWidePlanObstruction4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_RealWidePlanObstruction4D.lean) | 90 | 1 | `e4f0a0566d7918f61f6dae59ba5f0af65589988d97257bc0659dd1de525e1a20` | `2e56b3c7d06e8171b4ceaec944a5f48a24f56da2de20bda4346a7b1323d75624` |
| [ReparamWhitneyDisc4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ReparamWhitneyDisc4D.lean) | 101 | 3 | `517d36119cd2802eb8c85b069e6346238cb00103497831584ca0950329d01504` | `5f7a405d10cd2bd682452245f735c7ad68a4ca65638ffbd79302505e3143547a` |
| [SameBodyGeometry4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SameBodyGeometry4D.lean) | 218 | 2 | `0e7a1332d58d5b19837d15303f2ae3b5f33cfe2bf6dcc70d9dd1d63dd5cf4f22` | `b564f30b5059dacf1103b1ad77945590b14b74c7b88117f6aeb0f0e45cd9fe99` |
| [SelectedDonorReserve4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SelectedDonorReserve4D.lean) | 226 | 3 | `cc18c936ff0876ed36bbd6ac7404cb9d195925543f2a6bd1c6ce8b10e676e486` | `e811b19fb81a07cd9f8bf91098d458f64ad20f53a42e25db814c0eb00fb12aaa` |
| [SelectedSelfHit4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SelectedSelfHit4D.lean) | 139 | 5 | `1397af995e9940f33c9e9f4e4486f78492ccfb8eda3ea315b1400a231596aeee` | `11b03ad9c45035eb867680ae986558dff172bb122faf74c437b7555328f314a1` |
| [SelfTransferRim4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SelfTransferRim4D.lean) | 118 | 1 | `dc66973b4b80793d7620566d2155d98150b873c0a4228dca919229a1b104ca5b` | `a9c2b709b1e20a3b1be128b43b4763857af2feb436a96617af970096ce1a81fa` |
| [UniqueWhitneyBase4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_UniqueWhitneyBase4D.lean) | 156 | 5 | `a57430002e488a2649c58241f2059983bbc5dbbd3890f55450767165bc799633` | `77dc812b5f0af753ee84c87b0cf7aec6ed6d207a78cc2f6b2e4b8152f005f04c` |
| [WhitneyCoreInsertion4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_WhitneyCoreInsertion4D.lean) | 189 | 1 | `d1dc4b37ec53e48ff1268c78ff3ce60f71b4628da44ccb9b6c0c503c42c961c5` | `4a360b9f14a39c33d9692b9163c934bdc18898e4b0b2c425535b4847925403c4` |
| [WhitneyInsertionRoom4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_WhitneyInsertionRoom4D.lean) | 157 | 4 | `80435f8a941705fea4c0cd1b33aaed62f710c25623c56313e7f1045c0eb00dff` | `2816c96755f76aa8f68fb94f6de12869a99aad285c6566104f60cc4d1525bd4d` |
| [WhitneyKink4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_WhitneyKink4D.lean) | 225 | 2 | `30a4351752770b2848305464b4e2f7f2834b79a8b412c71565a52734c868cb1d` | `2e7b53fcdf5139732154b0d8caea81f49a64fe36b0ab2ecb91ae1861685689a0` |

The following messages are reproduced from the final target traces.

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ActualInput4D.lean:267:0: 'Poincare4DModern.Core.cdxAstra25_insert_positive_generic' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ActualInput4D.lean:268:0: 'Poincare4DModern.Core.cdxAstra25_positive_longitudes_on_selected_A' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_BalancedWhitneyModel4D.lean:140:0: 'Poincare4DModern.Core.cdxAstra25_balancedWhitney_distinct_heights' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_BalancedWhitneyModel4D.lean:141:0: 'Poincare4DModern.Core.cdxAstra25_balancedWhitney_preimage_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_BalancedWhitneyModel4D.lean:142:0: 'Poincare4DModern.Core.cdxAstra25_balancedWhitney_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_BalancedWhitneyModel4D.lean:143:0: 'Poincare4DModern.Core.cdxAstra25_balancedWhitney_flat' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_BalancedWhitneyModel4D.lean:144:0: 'Poincare4DModern.Core.cdxAstra25_balancedWhitney_crossings' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_BalancedWhitneyModel4D.lean:145:0: 'Poincare4DModern.Core.cdxAstra25_balancedWhitney_only_crossings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_DonorAvoidMarkedPoints4D.lean:109:0: 'Poincare4DModern.Core.cdxAstra25_full_donors_below_point' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_DonorAvoidMarkedPoints4D.lean:110:0: 'Poincare4DModern.Core.cdxAstra25_selected_donors_off_marks_below' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_DonorAvoidMarkedPoints4D.lean:111:0: 'Poincare4DModern.Core.cdxAstra25_selected_donors_off_marks' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_DonorAvoidMarkedPoints4D.lean:112:0: 'Poincare4DModern.Core.cdxAstra25_selected_full_donor_isCompact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EuclideanReservedTransfers4D.lean:179:0: 'Poincare4DModern.Core.cdxAstra25_reserved_self_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EuclideanReservedTransfers4D.lean:180:0: 'Poincare4DModern.Core.cdxAstra25_euclidean_reserved_self_transfers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EuclideanSelectedSelfPairs4D.lean:94:0: 'Poincare4DModern.Core.cdxAstra25_euclidean_legal_selected_self_pairs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_FramedSelfRim4D.lean:91:0: 'Poincare4DModern.Core.cdxAstra25_regular_self_source_annulus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_LowerWhitneyBand4D.lean:145:0: 'Poincare4DModern.Core.cdxAstra25_exists_lower_Whitney_band' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_LowerWhitneyBand4D.lean:146:0: 'Poincare4DModern.Core.cdxAstra25_lowerWhitneyBands' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_NormalizedPrepared4D.lean:197:0: 'Poincare4DModern.Core.cdxAstra25_normPiece' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_NormalizedPrepared4D.lean:198:0: 'Poincare4DModern.Core.cdxAstra25_normPrepared' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositiveProtectedSeam4D.lean:133:0: 'Poincare4DModern.Core.cdxAstra25_positive_protected_meridian_seams' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ProtectedBandTransport4D.lean:162:0: 'Poincare4DModern.Core.cdxAstra25_band_body_disc_core' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ProtectedBandTransport4D.lean:163:0: 'Poincare4DModern.Core.cdxAstra25_band_body_own_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ProtectedBandTransport4D.lean:164:0: 'Poincare4DModern.Core.cdxAstra25_band_body_quarter_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ProtectedBandTransport4D.lean:165:0: 'Poincare4DModern.Core.cdxAstra25_bandParam' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ProtectedBandTransport4D.lean:166:0: 'Poincare4DModern.Core.cdxAstra25_mem_pullbackEmbeddedDisc' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ProtectedPositiveUpstream4D.lean:160:0: 'Poincare4DModern.Core.cdxAstra25_protected_positive_prepared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ProtectedPositiveUpstream4D.lean:161:0: 'Poincare4DModern.Core.cdxAstra25_concrete_protected_parallel_S1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ProtectedWhitneyCharts4D.lean:136:0: 'Poincare4DModern.Core.cdxAstra25_replacement_own_carrier_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ProtectedWhitneyCharts4D.lean:137:0: 'Poincare4DModern.Core.cdxAstra25_replacement_protected_whitney_charts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ProtectedWhitneyCharts4D.lean:138:0: 'Poincare4DModern.Core.cdxAstra25_concrete_protected_whitney_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_RealWidePlanObstruction4D.lean:89:0: 'Poincare4DModern.Core.cdxAstra25_real_fixed_family_wide_plan_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ReparamWhitneyDisc4D.lean:98:0: 'Poincare4DModern.Core.cdxAstra25_paramWhitney_bij' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ReparamWhitneyDisc4D.lean:99:0: 'Poincare4DModern.Core.cdxAstra25_paramWhitney_transverse' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ReparamWhitneyDisc4D.lean:100:0: 'Poincare4DModern.Core.cdxAstra25_paramStage3' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SameBodyGeometry4D.lean:216:0: 'Poincare4DModern.Core.cdxAstra25_actual_sphere_to_torus_seam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SameBodyGeometry4D.lean:217:0: 'Poincare4DModern.Core.cdxAstra25_same_body_protected_meridian_seam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SelectedDonorReserve4D.lean:223:0: 'Poincare4DModern.Core.cdxAstra25_selected_donor_reserve_below' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SelectedDonorReserve4D.lean:224:0: 'Poincare4DModern.Core.cdxAstra25_selected_donor_reserve' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SelectedDonorReserve4D.lean:225:0: 'Poincare4DModern.Core.cdxAstra25_donor_images_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SelectedSelfHit4D.lean:134:0: 'Poincare4DModern.Core.cdxAstra25_parallel_handle_selected_self_pairs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SelectedSelfHit4D.lean:135:0: 'Poincare4DModern.Core.cdxAstra25_forced_B_partner_on_one_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SelectedSelfHit4D.lean:136:0: 'Poincare4DModern.Core.cdxAstra25_selected_self_hit_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SelectedSelfHit4D.lean:137:0: 'Poincare4DModern.Core.cdxAstra25_insert_forced_selected_self_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SelectedSelfHit4D.lean:138:0: 'Poincare4DModern.Core.cdxAstra25_two_parallel_forced_self_pairs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SelfTransferRim4D.lean:117:0: 'Poincare4DModern.Core.cdxAstra25_self_transfer_source_room' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_UniqueWhitneyBase4D.lean:151:0: 'Poincare4DModern.Core.cdxAstra25_protected_replacement_core_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_UniqueWhitneyBase4D.lean:152:0: 'Poincare4DModern.Core.cdxAstra25_new_hit_excludes_protected_replacement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_UniqueWhitneyBase4D.lean:153:0: 'Poincare4DModern.Core.cdxAstra25_unique_base_pushdown_lands_on_own_stage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_UniqueWhitneyBase4D.lean:154:0: 'Poincare4DModern.Core.cdxAstra25_two_disc_unique_Whitney_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_UniqueWhitneyBase4D.lean:155:0: 'Poincare4DModern.Core.cdxAstra25_exists_unique_Whitney_base' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_WhitneyCoreInsertion4D.lean:188:0: 'Poincare4DModern.Core.cdxAstra25_actual_whitney_core_insertion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_WhitneyInsertionRoom4D.lean:153:0: 'Poincare4DModern.Core.cdxAstra25_euclidean_rebanded_whitney_room' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_WhitneyInsertionRoom4D.lean:154:0: 'Poincare4DModern.Core.cdxAstra25_raiseWhitneyBand' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_WhitneyInsertionRoom4D.lean:155:0: 'Poincare4DModern.Core.cdxAstra25_whitneyInsertObs_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_WhitneyInsertionRoom4D.lean:156:0: 'Poincare4DModern.Core.cdxAstra25_isolated_whitney_room' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_WhitneyKink4D.lean:223:0: 'Poincare4DModern.Core.cdxAstra25_euclidean_framed_whitney_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_WhitneyKink4D.lean:224:0: 'Poincare4DModern.Core.cdxAstra25_insert_regular_whitney_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Read-only geometric inputs

| Declaration | Source SHA-256 | Compiled .olean SHA-256 |
| --- | --- | --- |
| [sub24Prot_exists_monotone_S1_and_sep_avoiding](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_03B_CloseHP1A_4D.lean) | `66d47d8dc439991c0410de19b8371b74f2726fbff086045e12f68dc2aa41017a` | `afe5205fb927fe80f1b4bb85733398774a97b81d3e836c1a7f18f3ec44101e04` |
| [caseASep_wideGlobalPlan_forces_all_caseA](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_07A_WidePlanCaseACollapse4D.lean) | `45b595ad0695c7db4ac0f47d9a81cb8214e71ec9909cf01a552bf2ff2dd5165a` | `a714b23f7547aa7f6fe4cb9dffa839167ddffccbedb9daa92a9655bd412f0c1c` |
| [cdxUltra25B_controlled_localized_self_hit_to_retained_point](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_89_ControlledSelfDonor4D.lean) | `a169a5bd388b41710ec41906ea0fe583dba62861554953c0f85467323613f1ae` | `cd22f0da771da995001c27e687135dfcb12256c93f131eda2e7af8eb3ce16125` |
| [cdxUltra25_actual_donor_regular_annulus](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_67A_ActualDonorRegularAnnulus4D.lean) | `23d1163acd208e2ad95dc60d0a36cf0b8632e0df69572b9094c887a9f3016931` | `2428cb88d347073bc7ed1782b1bbd3d5f8e4a4998303e805970b76f928046c92` |

## Historical receipts and earlier scope

## Selected positive-genus branch and controlled transfer

**F3-Sub2 remains open.** The same-body theorem takes an actual `p : S2BPuncIdx Sel` on a supplied legal separator and an all-Case-A selection. It chooses one wide body, identifies the particular slot with that exact puncture and constructs both child maps there. The B zero section is a smooth immersed disk with finitely many transverse double points. The full product fillings below are continuous. Producing the two `CdxUltra25WideCoreEntryCap` witnesses and a legal upstream example yielding its own `p` remains open.

### What is proved on one selected body

- `cdxAstra25_selected_positive_pair_fill` takes Stage-3 fullness, Stage-1 clearance with the crescent inclusion, an all-Case-A selection and a specified puncture. It chooses `lo, ρ, V, W, GN, B, j` once. The identity `(B.branch p.1).puncEquiv j = p.2` witnesses positive genus on **that** branch. The two full handle maps use that same `B,p.1,j`.
- The longitude agrees with the prescribed straightened entry at every normal parameter for base radius at least `59/64`, including the exact attaching map. An outer open annulus clears every selected body, including its own. Its full image lies in the image of the opposite generic cap's product interior and satisfies the strict `extra05_r1WhitRadius` control bound. This proves a definite portion of the collar specified by V3. The critical wider annulus and inner routing in `CdxAstra25TaperSpec` still require verification.
- The meridian agrees with the prescribed regular departure at every normal parameter on `2/3 ≤ ‖u‖ ≤ 1`. The whole open departure clears `cdxUltra25_directChildCarrierObs` and the whole closed departure clears the separated exact duals. Its entire zero section is a smooth immersion, self-transverse with finitely many ordered double points, all strictly interior. A strict-interior point leaves the entire open torus chart. The full handle has Round-1 cap control and its image is exactly the union of the immersed disk and the framed annulus. Both full handle maps clear the Stage-3 Whitney obstacle.
- `cdxAstra25_positive_childB_exit_clearance` proves the chart excursion for **every** continuous disk matching a meridian boundary selection. A single positive metric width around the thickened torus and the departure annulus works for all such disks. The degree obstruction concerns fillings confined to this chart. Existence in the ambient manifold remains open.
- The upstream controlled simple connectivity invoked for the fillings concerns the complement of `stage3WhitneyObstacle`. The target separately requires regular four-dimensional framing with the prescribed attaching data, open-core clearance from the direct child's body and Stage-1 carriers, avoidance of the specified neck/slab and inner attaching regions, and appropriate transverse filled pairings against `sep.M_B1`. The selected theorem formally proves failure of local injectivity at the handle center for each of these two maps. The A map collapses its whole inner zone of radius 117/128 to one point. The B map collapses its central normal fiber while retaining the full immersed zero section. A different regular filling remains possible.

### What can be moved in Figure 16.12

The radius bounds in these statements use `HasControlDiameter`. They bound distances between images under the control map `r`. The positive-distance obstruction in item 8 uses the ambient metric on `M`.

1. The must-separate intersections in Figures 16.10–16.11 are between the two capped-surface families. On a legal separator, `cdxAstra25_mustSeparate_cleared` verifies the actual generic closed cap cores miss both selected old meridian core families. The underlying `G.core_disj` also gives clearance from the full exact B duals. Intersections among the primed caps, including self-hits and B–B hits, belong to the push-down step in Figure 16.12. Intersections among the resulting top caps are allowed. Figure 16.13 uses a fresh contracted transverse capped surface. Thus collective B-core injectivity is one sufficient intermediate construction, with a stronger disjointness requirement than the final top-cap interface. [Chapter 16, Proposition 16.2 and Figures 16.10–16.13, printed pp. 233–237](https://doi.org/10.1093/oso/9780198841319.003.0016)
2. `cdxAstra25_reserve_transfer_bands` reserves dyadic offsets before separation or selection. The actual selected allocation is finite over each **receiving Stage-1 base** and gives pairwise disjoint, locally finite full donor tori. The cutoff in `cdxAstra25_unique_transverse_retained_pole` ensures that each sufficiently small donor's unique zero-sheet pole on the Whitney family is transverse, has the correct label and survives every closed Stage-1 excision. The full donor also misses all separated exact B duals, prepared inner cap framings and previously booked parallel tori. These are actual embedded donor surfaces with explicit offsets.
3. `cdxAstra25_transverse_donor_guiding_charts` constructs an actual four-dimensional chart and a positive-width collar about it along each physical crossing-to-donor route. It avoids third cap cores, Stage-3 protected sheets, old A cores and all exact B duals, including their necks and slabs. At the retained Whitney base the construction detours around the private point. The path goes through the receiving Stage-1 body. This is a guide for transferring the intersection, with individual chart supports and pairwise disjoint *donor tori*.
4. `cdxAstra25_choose_stepF_separator_with_control` constructs a legal separator directly from the Step F input `C0,B,D,E2`, the Stage-1 clearance and the actual `hMB_clear` hypothesis. It keeps `M_A1,M_B1,Z_fill_sep` exactly and retains the slab-clear scale on every full parallel framing. The chosen generic partner core and its receiving Stage-1 body admit a common open metric thickening of diameter bounded by the exact Whitney radius. On arbitrary prepackaged separators the independently proved unconditional bound for this route is `501/500` times the Whitney radius.
5. `cdxAstra25_choose_separator_transport_to_transverse_poles` chooses a separator, a generic family, a selection and the embedded donor family. For every selected hit it supplies a global smooth diffeomorphism carrying the hit to the retained transverse pole. The motion fixes the complement of an open set of diameter bounded by the exact Whitney radius that clears third cap cores, Stage-3, old A cores and all exact B duals. A whole positive-radius ball about the hit is sent off **all the original generic closed cores**. Each diffeomorphism acts on the ambient manifold. Moving both preimages of a self-hit by that diffeomorphism preserves their coincidence.
6. `cdxAstra25_choose_separator_with_distinct_push` chooses an actual Step F separator supporting a separate one-hit move at every distinct-label selected crossing. For one such crossing it constructs a `SmoothCap4D` with the original attaching map and deletes exactly the marked point from its intersection with the partner core. Every third core has the same intersection set as before. The whole moved framing, original moving framing, partner core and receiving Stage-1 surface share an open set of exact Whitney diameter, and the motion fixes its complement. The open moved core avoids every nonreceiving Stage-1 thickening and its closed core misses every old A core and exact B dual. Its marked point lies in the interior of the receiving punctured-torus chart. Distinct cap labels can share a Stage-1 base. In that case the exemption includes the moving cap's own base. Its self-double-point parameter set is unchanged. The quantifiers give a separate moved cap for each distinct-label hit. Simultaneous surgery and the elimination of self-hits remain open.
7. **The same moved cap reaches the actual donor pole.** `cdxAstra25_choose_caps_at_transverse_poles` chooses the separator, old base identifications, generic selection and a locally finite pairwise-disjoint donor family. For a selected hit on distinct labels the final smooth cap takes the original marked parameter to its own assigned transverse pole. The exact deleted intersection, all third-sheet intersections, the full parametrized attaching map, the self-double-point set, nonreceiving-stage avoidance and old exact-dual clearance survive the second slide. The full moved framing **together with the receiving stage** fits in the exact Whitney radius. The donor is transverse to the Whitney disk at that pole. Transversality of the moved cap to the donor remains open.
8. `cdxAstra25_retained_pole_correction_gap` quantifies the remaining body intersection. There is a physical radius `d > 0`, fixed by the pole, such that every disk through the pole maps a parameter neighborhood into the receiving stage. On that entire neighborhood, every map whose open disk misses the receiving stage differs from the first by ambient distance at least `d`. This applies to the very cap delivered by the preceding theorem. The marked contact cannot be cleared by an arbitrarily small correction. The obstruction applies to keeping this particular part of the moved cap. The existential factory remains open.

### What a complete tube would still require

The neck constructor `SwarmV5.exists_glued_neck_torus_chart_4d` requires distinct ends of an injective positive-length box, compatible regular framed germs and clearance from the rest of the donor. Meeting at one point supplies none of the parametrized seam equalities. The punctured-branch constructor requires `hseam_glue` on every normal fiber, `hbase_inter_torus`, an open neighborhood across the seam and two capped basis circles. With one punctured torus it produces a genus-one grope body. The disk-preserving operation `smooth_cap_tube_into_cap` instead takes an already framed target cap and an explicit two-ended tube. None of these constructors can be instantiated solely by the marked coincidence above.

### Acceptance and obstruction audit

| Requested endpoint | Verified status |
| --- | --- |
| A closed legal upstream positive-genus joint example with both prescribed core-entry caps | Open. The complete same-body filling theorem above starts with a specified puncture. The read-only `cdxUltra25_positiveJoint_actual_noPar_separator` constructs positive Stage-1 genus, ClosedLoc and the weakened `NoPar` separator on a concrete input. `cdxUltra25_positiveJoint_exact_sep_or_guard_hit` gives a literal separator or a specific B-hit Whitney disk meeting the parallel guard. The latter contacts may occur at different disk parameters. An actual selected Stage-2 puncture together with a legal exact separator remains to be exhibited. |
| `CdxUltra25BInnerCandidateFactory` | Open. A nonzero constant normal offset need not remove intersections between different parameters of an immersed meridian. The prior audited persistence theorem shows where such a push meets the forbidden core. Other choices of separator remain possible. |
| Pasting an unchanged standard embedded donor into a strict-inner B candidate | The donor's A and B attaching regions lie in `Zopen`. For the V3 B body, a fresh B seam disjoint from the original labelled parallel torus cannot lie in its open body. These formal obstructions enforce genuine tubing and reattachment. |
| `R2BSub25ChildAShellSpecV2` on the selected positive branch | Excluded by `cdxAstra25_selectedV2_iff_no_punctures` in the earlier audit. The exact same-body collar established here uses a literal entry map. It supplies no proof of full SpecV3 or the global `CdxUltra25BSelectedDirectChildLeaf`. |
| `CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCoreEntryPred` and `V0Sub2_Round1BranchHandoffV3` | Open. The selected input, Step F clearance and final tubing/relative framing and carrier clearances remain independent obligations. The available obstruction statements address specific methods. No counterexample to either quantified endpoint was established. |

The build used the prescribed Lean 4.35.0 toolchain and the shared `lean_slot_exec.sh` queue. Only the named Astra Lean sources and this handoff were authored in this sprint. The historical receipts below retain their original scope.

## Build receipts for the selected branch and transfers

Verified on 2026-12-07 at 22:40 UTC. All 21 named targets below completed in the shared build queue. Their Lake traces contain 43 theorem checks, zero target warnings and zero errors. Every module is under 600 lines and contains zero banned tokens. The scope of the warning audit is the named targets. Earlier module receipts follow this section.

| Module | Lines | Checks | SHA-256 of source | SHA-256 of compiled .olean |
| --- | ---: | ---: | --- | --- |
| [BaseSurfacePath4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_BaseSurfacePath4D.lean) | 109 | 1 | `57600eb0c683f2d0f1b59348f4d3f70a148f407a833dd9ab7e75ed7cd56c68c4` | `c32087e16ff17a56024274c719993ae8e15f615777ec58b3849990e52878fec5` |
| [ChosenSeparator4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ChosenSeparator4D.lean) | 315 | 1 | `7065d85729bdfec697730611741d7850739dd45e088ff503cc4868b346b5f9c2` | `b72345938583da53cae0d03f97f6d61ec135d67b398f1060919063a55c2b6a4a` |
| [ControlledDistinctPush4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ControlledDistinctPush4D.lean) | 322 | 2 | `1991801950854b2eb82ea952861fda3db2d9f62fb7118de5a802d5ecd7df4c89` | `40e3591f7735e5462bbd4a1ccd749202a9fb407e0c1dfa4d631c4c0e8ab17975` |
| [ControlledDonorTransport4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ControlledDonorTransport4D.lean) | 137 | 1 | `8fd1e727642f061274c62c3859c5153ce701044aa46014eeaeff48243bb9a453` | `10ae4800a4aad5e04b520d4a561a566194616fcb634bbbc538c625ab9a519987` |
| [ControlledPoleCap4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ControlledPoleCap4D.lean) | 299 | 3 | `c8db59fda89a8b23b5b1c8655359a5c5d9df9f436ebaa5ffa60f87e781f996eb` | `d33eb7df9ff8f06459c8d5643b15e46bc478817fbc2fc168b6e2ebb5a4c5f1fb` |
| [ExactBasePath4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ExactBasePath4D.lean) | 180 | 3 | `23c30c46c3984529b57e2fc06b9ed1f454ec91551e8533d4b4feb2e316bef514` | `8adb29122380d3e526bde96895c16e463857189d3410c6e10a85f91e841691cf` |
| [GuideDiameter4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_GuideDiameter4D.lean) | 586 | 4 | `4595dda30d0010a8b79ea277a80a15690693f79b8190eb0072f8855262b12dab` | `0d313cf926ace3c2b39cedde17d0c2d626d6bceec3d6ffdac753c943610e2f46` |
| [GuidingDonorChart4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_GuidingDonorChart4D.lean) | 193 | 1 | `803c6f151ed1518ab6a38ccb15fc14cc4cba3d1fadb7f03b5b06c687607e735a` | `f9de0a8c5edc902c3a19385ada46828667db1865ee0e8536a1130fe702f30e1c` |
| [PositiveChildB4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositiveChildB4D.lean) | 140 | 1 | `ebd619a1f1b03ae2ae4448e1201d9e8c560fabba58d5226efd44ece37e218f22` | `4c34456135a14acb1c8d725d6f7776b13e621ee2af763348362a6bb9946fdacd` |
| [PositiveInput4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositiveInput4D.lean) | 114 | 4 | `c86b2cd11c2b22571ccfd01996b190de81342be287e21159fd3f0c33a1f55f28` | `f396943965b222950becbb96dff7da1bd20b5d84d448abde510b49ab87618169` |
| [PositiveMeridianHandle4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositiveMeridianHandle4D.lean) | 272 | 2 | `7bec4dffe70359f37a63dd4237451b7bac18aff2f7592a76e18d30f837fdfde4` | `1f080edb53badc9c7581eca6c5e70c5ee4fd8029702e367d3852bc15c9a4e24e` |
| [PositiveMeridianImmersion4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositiveMeridianImmersion4D.lean) | 277 | 1 | `cbc16ab47067399851225e0d5fc0a6b2d1b3d4fd085099a44690377bf5c0aa55` | `80c9902b315eb793d6f4726150dd49c477347d5c4f6b8e4339e7ef9af5a5d37a` |
| [PositivePairFill4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositivePairFill4D.lean) | 135 | 3 | `c3d88b8b2c9b6146646c5e9f977b178fc35030542b43b37cc68aba209000e256` | `6b6e3d41a3c5d611552e311b7581c71ba65ccf68c5564fb08d729a39bb788238` |
| [ProductFramingFill4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ProductFramingFill4D.lean) | 236 | 2 | `ad731854abb7f7ab287354a7b21356d2d5642f9cab1df4456e83aa5e5642b64f` | `468c13d58ba4325739e6e218f8c9b119f415c104de24c87a408ee2cbd68af71e` |
| [PushdownDonorPath4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PushdownDonorPath4D.lean) | 128 | 1 | `bfa49ee44db78f515206e6e54ab3de4989b90eb5b13dabd770cfd0eed228c8c7` | `898c9b19cff11b97c55605953419f93a1c58f9ad96d699bf5586c70b54b84a3b` |
| [RetainedTransverseHit4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_RetainedTransverseHit4D.lean) | 104 | 2 | `05361deca6d6cce71595e867519389e296475f489daf33db09a89f0725a740c0` | `def11bb85b7a08e51509c04a97cb7bb1f500a5d0c0047239725342a13b090487` |
| [SelectedPairFill4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SelectedPairFill4D.lean) | 232 | 2 | `be0836821ab06193a9cf8e6ee1b9dc2c34236153de4528d28852dc392f9bddd4` | `b36e0cce549370fb2e34f9021235ddaa8be070a25fc5962eaa7f4f626b168acf` |
| [StageOneLanding4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_StageOneLanding4D.lean) | 152 | 1 | `8c6c6fefcbd5899eb8d4fc521f14000b6bf2ced6eaf5b5d7e8f4ea577810028b` | `ec6451b7247d7c6d044c0355898d7c2858ccff976fc2a3a39c0d196f36bcacd8` |
| [ThirdSheetClear4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ThirdSheetClear4D.lean) | 126 | 2 | `6fd7049ea01458cc754e3707d5a6f2d105d43d5a09238527230e3d2c4068bec5` | `ffaab01cd1f7fc7aff31d661d033443b2817ae717e8283e210ee0a71a15f62b7` |
| [TransferGeometry4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D.lean) | 296 | 4 | `0b56891527417fc032ee6320846deeaadea9428635074f366cfa318e938c3445` | `92c2b3ad3c6c481004311ed33c92afba37f7a0ebf719803ecff77d342b4efd9b` |
| [UniqueDonorPole4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_UniqueDonorPole4D.lean) | 94 | 2 | `2d51c6e6d25063f441063d3e1a32681561d29530c71ee0ddc5a12e53d966f8db` | `c2c27d4028e5637c12a7f6f24fefcee9a75c2c7cad87539fa9414eecf08fccaa` |

### Verbatim Lean axiom output for these targets

**BaseSurfacePath4D**

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_BaseSurfacePath4D.lean:108:0: 'Poincare4DModern.Core.cdxAstra25_torus_core_join_retained_Whitney' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**ChosenSeparator4D**

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ChosenSeparator4D.lean:314:0: 'Poincare4DModern.Core.cdxAstra25_choose_stepF_separator_with_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**ControlledDistinctPush4D**

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ControlledDistinctPush4D.lean:320:0: 'Poincare4DModern.Core.cdxAstra25_controlled_distinct_push' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ControlledDistinctPush4D.lean:321:0: 'Poincare4DModern.Core.cdxAstra25_choose_separator_with_distinct_push' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**ControlledDonorTransport4D**

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ControlledDonorTransport4D.lean:136:0: 'Poincare4DModern.Core.cdxAstra25_choose_separator_transport_to_transverse_poles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**ControlledPoleCap4D**

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ControlledPoleCap4D.lean:296:0: 'Poincare4DModern.Core.cdxAstra25_controlled_cap_at_retained_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ControlledPoleCap4D.lean:297:0: 'Poincare4DModern.Core.cdxAstra25_retained_pole_correction_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ControlledPoleCap4D.lean:298:0: 'Poincare4DModern.Core.cdxAstra25_choose_caps_at_transverse_poles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**ExactBasePath4D**

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ExactBasePath4D.lean:177:0: 'Poincare4DModern.Core.cdxAstra25_private_point_mem_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ExactBasePath4D.lean:178:0: 'Poincare4DModern.Core.cdxAstra25_retained_disc_join_off_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ExactBasePath4D.lean:179:0: 'Poincare4DModern.Core.cdxAstra25_torus_core_join_exact_clear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**GuideDiameter4D**

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_GuideDiameter4D.lean:582:0: 'Poincare4DModern.Core.cdxAstra25_stepF_move_with_support' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_GuideDiameter4D.lean:583:0: 'Poincare4DModern.Core.cdxAstra25_stepF_support_slab_control' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_GuideDiameter4D.lean:584:0: 'Poincare4DModern.Core.cdxAstra25_partner_guide_neighborhood' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_GuideDiameter4D.lean:585:0: 'Poincare4DModern.Core.cdxAstra25_partner_guide_neighborhood_at_Whit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**GuidingDonorChart4D**

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_GuidingDonorChart4D.lean:192:0: 'Poincare4DModern.Core.cdxAstra25_transverse_donor_guiding_charts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**PositiveChildB4D**

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositiveChildB4D.lean:139:0: 'Poincare4DModern.Core.cdxAstra25_positive_childB_exit_clearance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**PositiveInput4D**

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositiveInput4D.lean:110:0: 'Poincare4DModern.Core.cdxAstra25_donor_seams_mem_Zopen' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositiveInput4D.lean:111:0: 'Poincare4DModern.Core.cdxAstra25_retained_donor_excludes_seams' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositiveInput4D.lean:112:0: 'Poincare4DModern.Core.cdxAstra25_donor_clear_selected_exact_dual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositiveInput4D.lean:113:0: 'Poincare4DModern.Core.cdxAstra25_fresh_donor_B_seam_outside_V3_B_body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**PositiveMeridianHandle4D**

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositiveMeridianHandle4D.lean:146:0: 'Poincare4DModern.Core.cdxAstra25_prescribed_collar_and_core' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositiveMeridianHandle4D.lean:271:0: 'Poincare4DModern.Core.cdxAstra25_positive_meridian_handle' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**PositiveMeridianImmersion4D**

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositiveMeridianImmersion4D.lean:276:0: 'Poincare4DModern.Core.cdxAstra25_positive_meridian_immersion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**PositivePairFill4D**

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositivePairFill4D.lean:132:0: 'Poincare4DModern.Core.cdxAstra25_stage3_native_loop_fill' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositivePairFill4D.lean:133:0: 'Poincare4DModern.Core.cdxAstra25_wide_child_boundary_control' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PositivePairFill4D.lean:134:0: 'Poincare4DModern.Core.cdxAstra25_positive_pair_fill' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**ProductFramingFill4D**

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ProductFramingFill4D.lean:233:0: 'Poincare4DModern.Core.cdxAstra25_continuous_product_framing_fill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ProductFramingFill4D.lean:234:0: 'Poincare4DModern.Core.cdxAstra25_positive_pair_product_fill' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**PushdownDonorPath4D**

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PushdownDonorPath4D.lean:127:0: 'Poincare4DModern.Core.cdxAstra25_pushdown_paths_to_reserved_donors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**RetainedTransverseHit4D**

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_RetainedTransverseHit4D.lean:102:0: 'Poincare4DModern.Core.cdxAstra25_donor_hits_avoid_closed_excision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_RetainedTransverseHit4D.lean:103:0: 'Poincare4DModern.Core.cdxAstra25_retained_transverse_donor_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**SelectedPairFill4D**

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SelectedPairFill4D.lean:229:0: 'Poincare4DModern.Core.cdxAstra25_straight_entry_continuous_completion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SelectedPairFill4D.lean:230:0: 'Poincare4DModern.Core.cdxAstra25_selected_positive_pair_fill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**StageOneLanding4D**

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_StageOneLanding4D.lean:151:0: 'Poincare4DModern.Core.cdxAstra25_pushdown_path_to_stage1_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**ThirdSheetClear4D**

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ThirdSheetClear4D.lean:124:0: 'Poincare4DModern.Core.cdxAstra25_thirdCores_geometry' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ThirdSheetClear4D.lean:125:0: 'Poincare4DModern.Core.cdxAstra25_retained_donor_avoids_caps' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**TransferGeometry4D**

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D.lean:292:0: 'Poincare4DModern.Core.cdxAstra25_chord_clear_separator_room' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D.lean:293:0: 'Poincare4DModern.Core.cdxAstra25_reserve_transfer_bands' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D.lean:294:0: 'Poincare4DModern.Core.cdxAstra25_mustSeparate_cleared' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D.lean:295:0: 'Poincare4DModern.Core.cdxAstra25_transfer_copies_at_partner_bases' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**UniqueDonorPole4D**

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_UniqueDonorPole4D.lean:92:0: 'Poincare4DModern.Core.cdxAstra25_full_donor_hit_angles' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_UniqueDonorPole4D.lean:93:0: 'Poincare4DModern.Core.cdxAstra25_unique_transverse_retained_pole' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Proposition 16.2 sprint

**The general B-cap factory and the unconditional frozen handoff remain open.** On a specified legal separator, a family of embedded, framed Whitney disks covering the actual B–B coincidences suffices for all six inner-candidate tests. The build also establishes precise obstructions to using the available dual spheres and pushing a B–B coincidence to the attaching circle. No construction here supplies the required Whitney disks on every intersecting input. No legal prepared input is known here to defeat every choice of separator.

### What the relative Whitney move achieves

`cdxAstra25_innerCandidate_of_relative_whitney` produces the smooth cap family of `CdxUltra25BInnerCandidateGeom sep` from `CdxAstra25RelativeWhitneyData sep` and the actual Stage-3 fullness witness. The moving strips lie strictly inside the half disks. A stationary sheet may include a point of a frozen outer B core. The construction protects the untouched sheets, preserves the whole outer B framing at every normal parameter, and enforces strict-inner separation from both specified obstacles and from the original outer B cores. Its control radius is exactly `extra05_r1WhitRadius η_fill`. The replacement separator retains the two original base meridian families and `Z_fill_sep`. Intersections with the parallel A cores remain legal.

The older `Sub25BInjCleanBBWhitneyData` already implies that each original strict-inner B core misses the **entire swept outer slab**. A putative slab hit must be covered by a moving arc, hence belongs to the corresponding closed Whitney lens, which by hypothesis misses the slab. The new data request coverage only of distinct B parameters with equal image. If the B cores are already jointly injective, the empty family satisfies the new data. Thus the *existential* separator choice admitting this surgery is equivalent to the original global factory. Proving universal existence still requires a geometric construction on the inputs with collisions.

`cdxAstra25_sub2_of_chosen_whitney_or_clean_meridians` reaches the exact frozen proposition from two explicitly named inputs. Sub2.4 must supply a chosen separator with either this surgery data or clean base meridians. On the remaining child branch, `CdxAstra25SelectedLocalTaperMeridians` must supply the local taper and ChildB cap entries on one selected body. The first input can depend on the original pairing and slab fillings. Separately, `cdxAstra25_stageAwareCaseA_of_clean_meridian_repair` reaches `V0D03StageAwareCaseAChoice_ClosedLoc` from a clean-meridian repair on colliding inputs. These are conditional handoffs.

### Which surfaces the donors actually meet

- On the raw Stage-3 sphere `G' i`, the preimage of `stage3WhitneyObstacle P S.F'` is its single intersection parameter with `F' i`. A compact retained part admits a uniformly positive normal width disjoint from this obstacle exactly when it omits that parameter.
- The same issue survives small **constant normal copies**, uniformly in the copy. On each such copy a point on the protected `F' i` stays a fixed positive domain distance from **all** contacts with the union of a generic family's full cap framings. Deleting any collection of sufficiently small neighborhoods around those contacts leaves a point that cannot belong to the framing of a legal replacement cap. This excludes a tube that retains that part of the original donor.
- For the exact-neck contraction and actual Stage-1 clearance, `cdxAstra25_contracted_donor_clear_initial_and_generic` constructs a sphere transverse to the prescribed Whitney disk. A positive normal thickness simultaneously misses every initial and generic parallel cap core, including every B core. The width may depend on the sphere label. This particular choice supplies no intersection pole on a B cap. A different donor remains possible.
- Every normal disk over the B attaching circle lies in the Stage-1 thickening. For a path on a moving target sheet whose base parameter goes from radius below one to radius at least one, avoiding that thickening forces normal radius **greater than one** at some base-circle crossing. An interior coincidence tracked on the zero sheet of another varying legal B cap therefore cannot exit this way.

### Using the complementary punctured sphere as a disk

Excising the protected pole itself gives a different operation. The punctured sphere has a global stereographic parametrization with a smooth positive normal width. `cdxAstra25_punctured_dual_regular_tube` proves that its full parametrization has bijective derivative throughout this width, avoids the Stage-3 obstacle, and keeps the donor's original control diameter. The width can decrease toward the removed pole. Every loop lifting to the punctured parameter sphere has a continuous filling there with a uniform positive width on its compact image.

The local and global fillings can be compared on **exactly the same parametrized circle**. For every neighborhood of the protected intersection, `cdxAstra25_pole_meridian_complementary_filling` finds a smaller open set containing an embedded donor disk. Every continuous filling of its rim inside that set meets the protected sheet at a strict-interior point. The explicit complementary disk `puncturedSphereCap` fills the identical rim and leaves the open set at a strict-interior point. Its full positive-width tube clears the entire Stage-3 obstacle at the original diameter.

`cdxAstra25_stage3_clean_small_punctures_iff` gives the precise remaining injectivity condition for this recipe. For each fixed inner radius `0 < a ≤ 1`, the complementary disks can be jointly injective on `‖u‖ < a` for arbitrarily small cuts if and only if the original raw dual sphere cores are jointly injective. The excision radius can vary by sphere. Each ordered self-hit or cross-hit on the original spheres lies off both protected poles by the no-triple condition, and both original preimages survive in the strict inner disk for every sufficiently small cut. The threshold is allowed to depend on the hit. This equivalence concerns actual restrictions of the sphere cores. It leaves open modifications of the donor, the corridor, or the separator.

There is already a construction at the original B seam. `swarmW07_meridianB_dual_tube_of_cleanChart` tubes the model B meridian into a displaced dual of its designated protected sheet. Under its stated clearance hypotheses it keeps the outer framing and produces a regular immersed disk clear of the Stage-3 obstacle. The factory additionally requires collective B-core injectivity and avoidance of the round-one `Zopen` and `Zcore` on the chosen stage.

The base-meridian pairing `sep.hM1_pair` and the geometric pairing extracted by `cdxUltra25B_base_geometric_whitney_pairs` retain controlled continuous fillings. They concern the base sheets. The relative move additionally uses smooth embedded Whitney disks on the actual parallel B sheets, with disjoint supports, framed matching strips, and clearance from the two prescribed obstacles. There is still a gap between these inputs. Likewise the Euclidean wall-crossing example in `Sub25BInj_03B` proves an obstruction for its specified boundary and obstacle. Realizing those data in a legal prepared stage would be necessary for a counterexample to the global factory.

Proposition 16.2 separates caps belonging to the two capped-surface families. Finger moves there can create intersections within each family. The proof then pushes cap intersections onto a bottom stage and tubes into a parallel transverse surface to obtain height-two gropes. It contracts a fresh parallel capped surface for the next dual. Applying that argument to this Lean goal still requires a smooth disk for each fixed outer B half-collar with the prescribed clearance and diameter. The distinction occurs explicitly in Figures 16.9–16.13 and Remark 16.3. [Politarczyk, Powell and Ray, Chapter 16, pp. 233–237](https://doi.org/10.1093/oso/9780198841319.003.0016)

### ChildA on the selected body

The earlier V2 equivalence below shows why `R2B_09C` cannot discharge ChildA at positive genus using the V2 interface. The new V3 theorem `cdxAstra25_specV3_requires_opposite_cap_thinning` identifies a concrete point of the opposite generic framing that any longitude-bearing V3 body must omit. Its base radius is exactly `1 - c_Lam / 64` and its first normal coordinate is `8 * τ_star`. For a fixed body and slot, `r_near ≤ a < 1` and `δ_τ ≥ d > 0` force a uniform positive lower bound on `c_Lam`, independent of the certified slab center. This is a necessary condition for V3. Neither condition rules out a correctly thinned chosen body.

The independent selected-body supplier in `R2B_09D3` still needs a successful build. The lead's GPT30-235 receipt records a failed build at 21:36 UTC, with the first diagnostic at line 235 and an unknown transition field at line 240. On the audited source revision starting `764d6515`, the local `hParRoom_caseA` helper also permits a negative width. Taking `δ_t_m = -1` contradicts its squared-radius bound. The three callers use positive widths, for which the compiled `cdx25p1_caseA_path_room` gives a suitable stronger estimate. These implementation issues leave the V3 selected-body construction open at that checkpoint. [Lead build receipt](../CLAUDE_LEAD_MSG_30.md)

## Build receipts for the Proposition 16.2 sprint

The nine new modules passed named builds through `../tmp/lean_slot_exec.sh` using the pinned Lean 4.35.0 toolchain. The final traces contain zero target warnings or errors. All 28 public declarations are printed below, each with exactly the three permitted axioms. Every source is under 600 lines and passes the requested banned-token scan, including comments. Verification time was 2026-12-07 21:43 UTC. The earlier sixteen modules and their receipts follow.

| Module suffix | Lines | Source SHA-256 | Built .olean SHA-256 | Axiom checks |
|---|---:|---|---|---:|
| [InnerObstruction4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_InnerObstruction4D.lean) | 547 | `5bd21a2901ed6fd17058bfd0db4be45a0f20f32e017729900d07e354a1bdfc99` | `af6890b71cc927aebac9a7877334ceb5d7b6a90ef4ac1d216d49bafcef329bb2` | 6 |
| [WhitneyHandoff4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_WhitneyHandoff4D.lean) | 58 | `b14cb9823556f11f621f6e6ac4bad175bfb088c3cc29616500fe4dbcc8c4c8b2` | `26ac96be204d8dc46c17f272e108553679155d51ac7094ea6947eef354072b28` | 3 |
| [ContractedDonor4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ContractedDonor4D.lean) | 120 | `877cf0e5a956e7f4358fafaa264b11b0ac2842a709580a753cb0b1a86ccf510b` | `892da7118c5cc0286468a186c4dccbf93a99cfb32e0ae59008ba557d54fd6742` | 1 |
| [DualSupport4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_DualSupport4D.lean) | 99 | `3ced19829569702a244b7d018d88f19e7ea028b7af19544c780fe5ab0078cc03` | `2d41e9cf9ff1dfe7df0c129a13dcf403eab9b1be951418771bf5a5d856ecd36b` | 4 |
| [DualExcision4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_DualExcision4D.lean) | 178 | `fa12762f511aef79ffa9d8f18042c09c87b894002dc530f6ef90c064e55de17f` | `f39df3faa3b70e8d1afac298df07c90184f5c359e2d083a0f50f6b05d626a71c` | 3 |
| [PoleMeridian4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PoleMeridian4D.lean) | 253 | `3e16359740f5f4877046669c335a402b8be30d47c05f5c549159491ac0fc00d6` | `11d60f1749b6a77f7c421d164a7c99d59dcd88e6c8c1cfa3593e4c6358b01f72` | 3 |
| [PuncturedDonor4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PuncturedDonor4D.lean) | 113 | `66aaa44a77f36f32eaa7732ea163bd12d33de215690f3759f52c0a91125e8c6c` | `bb0b21ad71e4c6f42630fda1eb3f8c1aed523230960968b0c9a4971e7f4792e7` | 2 |
| [PunctureHits4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PunctureHits4D.lean) | 135 | `802b876f594db54268b147ecc99d6f310b1123ad92e6e66cb53778b8c27b05d0` | `17a3ca2b46e5f0bd29f496959b189486a5dcc9f8c535ab5908d80aac797ac23c` | 3 |
| [ChildAEntryAudit4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ChildAEntryAudit4D.lean) | 165 | `804a592534912c663c3d5e89040cc77c987eabc0a3efa0ba48607a7a25c61a67` | `f9a9d78edb146ff62f3fb8c0c79c518c2ef8cf860aa13907be0f8c3bb366df2c` | 3 |

### InnerObstruction4D

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_InnerObstruction4D.lean:541:0: 'Poincare4DModern.Core.CdxAstra25RelativeWhitneyData' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_InnerObstruction4D.lean:542:0: 'Poincare4DModern.Core.cdxAstra25_empty_whitney_of_initialBCores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_InnerObstruction4D.lean:543:0: 'Poincare4DModern.Core.cdxAstra25_factory_iff_relative_whitney_choice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_InnerObstruction4D.lean:544:0: 'Poincare4DModern.Core.cdxAstra25_whitney_requires_initial_slab_clearance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_InnerObstruction4D.lean:545:0: 'Poincare4DModern.Core.cdxAstra25_fresh_separator_of_relative_whitney' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_InnerObstruction4D.lean:546:0: 'Poincare4DModern.Core.cdxAstra25_innerCandidate_of_relative_whitney' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### WhitneyHandoff4D

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_WhitneyHandoff4D.lean:55:0: 'Poincare4DModern.Core.CdxAstra25WhitneyOrCleanMeridians' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_WhitneyHandoff4D.lean:56:0: 'Poincare4DModern.Core.cdxAstra25_sub2_of_chosen_whitney_or_clean_meridians' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_WhitneyHandoff4D.lean:57:0: 'Poincare4DModern.Core.cdxAstra25_stageAwareCaseA_of_clean_meridian_repair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### ContractedDonor4D

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ContractedDonor4D.lean:119:0: 'Poincare4DModern.Core.cdxAstra25_contracted_donor_clear_initial_and_generic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### DualSupport4D

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_DualSupport4D.lean:95:0: 'Poincare4DModern.Core.cdxAstra25_attaching_fibre_mem_stage1' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_DualSupport4D.lean:96:0: 'Poincare4DModern.Core.cdxAstra25_pushDown_room_requires_entire_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_DualSupport4D.lean:97:0: 'Poincare4DModern.Core.cdxAstra25_pipe_exit_forces_normal_exit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_DualSupport4D.lean:98:0: 'Poincare4DModern.Core.cdxAstra25_moving_B_hit_cannot_exit_on_zeroSheet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### DualExcision4D

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_DualExcision4D.lean:175:0: 'Poincare4DModern.Core.cdxAstra25_dual_retained_width_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_DualExcision4D.lean:176:0: 'Poincare4DModern.Core.cdxAstra25_parallel_dual_excision' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_DualExcision4D.lean:177:0: 'Poincare4DModern.Core.cdxAstra25_generic_dual_puncture_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### PoleMeridian4D

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PoleMeridian4D.lean:250:0: 'Poincare4DModern.Core.cdxAstra25_poleDisk' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PoleMeridian4D.lean:251:0: 'Poincare4DModern.Core.cdxAstra25_stage3_pole_meridian' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PoleMeridian4D.lean:252:0: 'Poincare4DModern.Core.cdxAstra25_pole_meridian_complementary_filling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### PuncturedDonor4D

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PuncturedDonor4D.lean:111:0: 'Poincare4DModern.Core.cdxAstra25_punctured_dual_regular_tube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PuncturedDonor4D.lean:112:0: 'Poincare4DModern.Core.cdxAstra25_punctured_dual_fills_lifted_loop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### PunctureHits4D

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PunctureHits4D.lean:131:0: 'Poincare4DModern.Core.cdxAstra25_stage3_clean_small_punctures_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PunctureHits4D.lean:132:0: 'Poincare4DModern.Core.cdxAstra25_puncture_eventually_lifts_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_PunctureHits4D.lean:133:0: 'Poincare4DModern.Core.cdxAstra25_stage3_puncture_retains_ordered_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### ChildAEntryAudit4D

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ChildAEntryAudit4D.lean:160:0: 'Poincare4DModern.Core.cdxAstra25_fixed_body_uniform_slab_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ChildAEntryAudit4D.lean:161:0: 'Poincare4DModern.Core.cdxAstra25_fixed_body_v3_compression_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ChildAEntryAudit4D.lean:163:0: 'Poincare4DModern.Core.cdxAstra25_specV3_requires_opposite_cap_thinning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Earlier verified handoff at 21:15 UTC

**Open.** The B-cap inner-candidate factory remains unproved. There is a verified positive-genus obstruction to the proposed R2B V2 unification, an exact description of when that unification works, and a conditional handoff to the frozen Sub2 statement using a different ChildA clearance condition. Neither Sub2.4 nor the last atomic item is discharged here.

## The two quantifiers that matter

For a fixed `sep` and the actual stage-3 fullness data, `cdxAstra25_innerCandidate_iff_base_preserving_separator` identifies the six candidate tests with existence of a legal replacement separator carrying collectively injective parallel B cores. That replacement keeps the two base cap families and `Z_fill_sep` exactly. In the reverse direction, inclusion of the forbidden core sets suffices to transport candidates between witnesses. The replacement construction also retains the original parallel A caps.

The global `CdxUltra25BInnerCandidateFactory` gets only the existence of a legal separator and may choose one. The theorem `cdxAstra25_factory_iff_injective_separator_choice` identifies it exactly with `CdxUltra25BPostSeparationChoice CdxUltra25BInitialBCoresPred`. A transverse base crossing in one separator obstructs its sufficiently small normal push-offs and arbitrarily close simultaneous cleanings. The global choice question stays open. No instance is exhibited in which all admissible separators fail.

## What happens to the proposed normal push-off

1. In `extra05E_sub25_Zcore sep x` the forbidden meridian pieces include the zero sections of **all** separated A and B base caps. The formula also includes the exact neck/slab contribution and the exterior obstacle for the branch. A nonzero vector distinguishes two points in the same parameter fiber. Distinct fibers can still have the same image under an immersed framing. Independently, `Zopen` includes all stage-1 thickenings, `v0Stage4Obs`, and the crescents. New intersections with parallel A caps are allowed by the six tests.
2. `hM1_hit_inner` and `hM1_hit_transv` place each nontrivial base meridian coincidence with a B sheet strictly inside both half disks and impose transversality. `hM1_pair` supplies pairing/filling data. These fields allow transverse self, B–B, and A–B coincidences. The normal-graph persistence theorem puts the perturbed intersection in a specified open subpatch. Applied to the meridians, it produces a strict-inner point in the actual `Zcore` for every sufficiently small smooth graph in the local value-and-derivative bounds. The constant-offset corollary covers both signs and all admissible parallel-fiber widths.
3. `cdxAstra25_clean_meridians_iff_continuously_approximable` proves the exact limit of small displacements. Arbitrarily close continuous changes of **both** base families can eliminate every labeled strict-inner coincidence with B if and only if the original B cores are already jointly injective and miss the original A cores. The approximating maps have no framing or boundary constraints. The proof uses robustness of a transverse crossing on two chosen source neighborhoods and, for self-hits, keeps the neighborhoods disjoint. The two additional outer-framing conditions of the clean-meridian construction still require proof.
4. For a parallel B cap, the radius-one-half seam already forces a positive ambient excursion, uniformly over every smooth cap with that seam. The proof uses the boundary winding of the second chart coordinate. If an inner disk stays in the radius-four chart ball, it must meet the first coordinate plane outside radius one. For the actual canonical stage-3 assembly the full first-plane sheet extends through radius four, so a strict-inner point must leave the radius-four chart ball. The separate clearance from the compact raw framing has a fixed positive margin for a specified branch. Even the legal initial cap obeys this conclusion. These necessary excursions are compatible with the factory’s diameter condition, which is measured after the control map `r`.
5. The exact radius in `CdxUltra25BInnerCandidateGeom` is `extra05_r1WhitRadius η_fill`. `cdxAstra25_relative_frame_control_iff` proves that control on the union of the full frozen outer frame and the zero section is equivalent to control on a smoothly thinned full framing with the same core and outer frame. The strict inequality at the stated radius survives the thinning. Uniform smallness in the ambient metric is a different hypothesis.

A conditional positive result, `cdxAstra25_candidate_of_transported_approximations`, combines the continuous approximation criterion with the stage-3 outer-meridian clearance. Given stage-1 clearance and the approximations in the preceding criterion, it suffices for each strict-inner base point to come from a prepared A framing point or a strict-inner prepared B framing point under an injective ambient change fixing the B outer framings. The change can vary with the point. This covers some movements outside the original carriers. Sub24’s concrete E.2 support estimate also permits points in Whitney push-off sets; the constructor does not supply this transport condition on all such points.

The fixed-carrier obstruction in CaseASep_04 and the moving-core obstruction in CdxUltra25_46B motivate leaving the old carrier. The available dual intersections are attached to named Whitney cores or earlier sheets. To pipe a B coincidence away, the repository’s smooth tubing construction needs an actual pipe, the relevant intersection with its dual, and controlled clearance along the tube. A continuous filling disk from the pairing does not supply these data. No embedded, controlled, obstacle-clear replacement for every selected case has been constructed.

The disc embedding theorem of Powell, Ray and Teichner gives locally flat disks under a good fundamental group hypothesis and algebraic dual-sphere hypotheses. Applying it here would also require a smooth framed realization with the prescribed outer half and control in the obstacle complement. [Powell, Ray and Teichner, Theorem A](https://arxiv.org/html/2006.05209v3)

## The ChildA obstruction and its scope

The read-only sibling theorem `cdx25p1_childA_specV2_no_positive_genus` proves that **any positive-genus slot on a literal branch contradicts its R2B V2 certificate**. Take the opposite-cap normal coordinate $(8τ,0)$. At the attaching circle the transition maps to the model torus, which is disjoint from the compact pinched shell. The V2 slab therefore contains an open one-sided neighborhood approaching that circle from below radius one. The opposite body retains an outer tail of its subcap, with the same attaching map. A retained point belongs to the body union and satisfies the slab exclusion. The sibling theorem `cdx25p1_selectedWide_no_OutCor_to_specV2` applies this also to an actual selected punctured wide body carrying its genuine OutCor certificate.

On any selected wide body D, `cdxAstra25_selectedV2_iff_no_punctures` proves the converse as well. Empty selections give the Voronoi/chart data and make every per-puncture V2 field vacuous. `cdxAstra25_no_punctures_iff_generic_injective` identifies this with **joint** injectivity of the selected generic A and B cores. `cdxAstra25_r2b_provider_iff_no_punctures` makes the corresponding equivalence at the full provider level. B-only injectivity allows A–B hits and hence gives a weaker conclusion. The R2B V2 theorem’s `k = 0` is a valid implication from that certificate. It does not discharge ChildA for the positive-genus case.

The older fabricated-body obstruction to a universal ChildA interface lacks the OutCor field `hBA_sub_Mopp`. Neither it nor the V2 contradiction refutes joint satisfiability of the three factories on the original `sub25SealOutCorSpec`. There is no proof here of those three factories.

## A ChildA handoff using local clearance

`cdxAstra25_exists_wideBody_with_r2b_entries` selects **one** genuine wide body and realizes all its longitude entries with prescribed radial windows and positive vertical tolerances. Each straightened entry agrees with the actual attaching map on the whole attaching region. It uses literal V3 clearance and all-Case-A puncture data.

The stronger `cdxAstra25_exists_wideBody_with_clear_straight_tails` chooses a target lower radius at least as large as the requested lower bound in `[3/4,1)` and one wide body supporting all the entries simultaneously. For every longitude there is `a ∈ [59/64,1)` such that the entire source collar `a ≤ ‖fst z‖ < 1`, including all closed normal fibers, maps away from **every** branch body carrier. The proof uses the true glued wide shell for the own-body part. The boundary at source radius one is the prescribed attaching map. The same chosen entries meet the numerical width bound used by the transition-band constructor below. A compact lower annulus suffices for the remainder of the entry test.

`CdxAstra25TaperSpec` retains the frozen R2B V1 shell data, parameter room, entry bundle and corridor conditions. Its middle-zone clearance stops at radial coordinate `1 - c_Lam / 64`. Its outer-zone test uses the actual straightened-entry image over source radii strictly between `29/32` and one. Compactness supplies a target radius strictly below one for the whole closed entry handle, including its attaching circle. The premises still include near-inner clearance, corridor clearance and the V1 conditions. Their simultaneous existence on the chosen body remains open.

`cdxAstra25_modelTaper_of_local_spec` constructs the literal R2B model taper under these tests. It adapts the frozen R2B_09C analytic proof, gluing the same smooth maps, retaining the derivative and core-injectivity estimates, and using the two local clearance tests at the corresponding points. The R2B_08C assembler then gives `Extra05ESub25ChildAData` on the very same body. The construction does not assume the impossible V2 vertical slab.

For constructing the local specification there is a narrower sufficient test. `cdxAstra25_taperSpec_of_transition_band` takes the base/corridor/middle fields in `CdxAstra25TaperInputs`, a positive shell-width threshold selectable before the plan, and actual straightened-image clearance over the single compact source annulus `59/64 ≤ ‖fst z‖ ≤ 61/64` with all closed normal fibers. These give the complete local spec consumed by the literal ChildA assembler. Below `59/64` the middle test applies. From `61/64` up to the attachment the R2B radial factor is one, so the actual entry lies in the V1 radial gap. The proof uses the R2B straightened map in both bands. The compact transition interval together with the base/corridor/middle obligations remain genuine hypotheses.

## Frozen endpoint and remaining geometry

The theorem `cdxAstra25_sub2V3_of_inner_candidate_local_taper_meridians` concludes exactly

```lean
V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3
```

from `V0Sub2_4_Round1CapSeparation_V3`, `CdxUltra25BInnerCandidateFactory`, and `CdxAstra25SelectedLocalTaperMeridians`. The last premise requests one selected wide body carrying the local taper spec and direct ChildB core-entry caps. It is needed only on selected Case-A inputs with a coincidence in the initial joint core map. The no-puncture case already has a direct handoff.

A second route, `cdxAstra25_sub2V3_of_clean_repair_local_taper_meridians`, takes ordinary Sub2.4, `CdxAstra25CleanSeparatorRepair`, and the same ChildA/ChildB provider. On the actual V3-clear Sub2.4 input, the repair is needed only when the initial parallel B cores have a collision. It can select a fresh legal separator whose base B cores are inner-injective, whose strict-inner B and A base cores are disjoint, and whose two base families’ strict-inner cores miss all original outer B framings. This uses the sibling theorem `caseASep_innerCandidateGeom_of_clean_MB1` and the selected Case-A handoff. The clean replacement is a sufficient geometric alternative and its universal existence is open. Neither route supplies an unconditional proof of the frozen endpoint.

## Build and integrity record

16 owned Lean modules and 53 explicitly declared public structures, definitions, and theorems passed the target checks. Every module had a successful named Lake build through the required queue. Each target trace contains zero warnings and errors. Each source contains fewer than 600 lines and passes the requested banned-token scan. The literal output below also verifies the transitive theorem dependencies against the three allowed axioms.

Hashes below use SHA-256. Verification time was 2026-12-07 21:15 UTC. Only Astra25 Lean sources and this report were authored by this lane.

The build command for each named module was

```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build "Poincare4DModern.Core.${Mod}"
```

In the table, `Mod` is `BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_` followed by the listed suffix. Each link opens the exact source.

| Module suffix | Lines | Source SHA-256 | Built .olean SHA-256 |
|---|---:|---|---|
| [ApproximateMeridians4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ApproximateMeridians4D.lean) | 175 | `28d55830cf4061b907330de6928b9473b2f65abc25b884a83c6d7011d29e0ddd` | `e4f0ed10a12687e080643ec0a8f8cb197c5a1060a20846d8d603f9f1f0b1c43c` |
| [CleanChoice4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CleanChoice4D.lean) | 123 | `73c00bfe6b3a3c8edc40f326ed643ea0e214404f79647c21e963beddd7322c85` | `5c6be536c9d258aee1ce0fdc4ee82977de7564bf258034ca3e438645e0c42b94` |
| [CoreControl4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CoreControl4D.lean) | 118 | `b5401360afb7a4ec7e07f994594e6707fa4a3ff54103d8506dd7d5b1f56cc37e` | `3767399bb5fe51f903f6ffe3a1c6ec99b00e5ea29b2758c56181a6d03081ea81` |
| [EntryBody4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EntryBody4D.lean) | 278 | `7453e8626006ada2f2fcb5dc31d42a2b430b0e3039063835dcd5fcb8029c77ea` | `0b7c837ecb4a9e19c690b520c0dc383d0b40bb82637a4d44c378254bc417f10d` |
| [EntryCutoff4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EntryCutoff4D.lean) | 55 | `51f2fcb68ee156f19cea21f02cba90587f4719e6f4be33478949af197b5139d5` | `d43814d85917caf56689e9511ff61ad742a55846bc24e182c1020d302abc553b` |
| [EntryGap4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EntryGap4D.lean) | 135 | `ab2c5432801adbe8dc1aa12c71d36de2a553b8ea09b15bcf5d572af70e1ac6b1` | `8eefbd4431a0d89d20b2bedb2177a01d279b4d3fa32b40173e2dea5aba06e256` |
| [FactoryCriterion4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_FactoryCriterion4D.lean) | 125 | `0111c65d19b7648344829af7e040a3ab91e06fa35c4601a849d33c5995b69173` | `ddf3aabdda3124874205f541659dc99aac2bd9f59d9c584d1020cca62d53e7b4` |
| [InnerGeometry4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_InnerGeometry4D.lean) | 273 | `5cf21bcd224b39f5ffafd2a61e7a6babb5cb9296f3ddf8225bcbba0b01e94401` | `f9f2b65556d4b98fd70b43d4e78613605cb483e2354b26151316cb52c82115f6` |
| [LocalTaper4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_LocalTaper4D.lean) | 588 | `9da4f2e2d0af0f79a2107818e320895d2fb425f7c07a1f09e07e5457913ea6c6` | `aa269b345f54b7d336fd96746eb24d97136557c0b4b6ccd94a6a9b4f05059e2e` |
| [LocalTaperHandoff4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_LocalTaperHandoff4D.lean) | 106 | `d8f4ed7fa6ff5277120db3cda7a9d688a236a636419ea9f697749e79b52c3f60` | `57a59c473498eeedb84b5270bc134fa76c25e77e70b640cd4bcb0c5b5c8caa5c` |
| [SeparatedPushoff4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SeparatedPushoff4D.lean) | 141 | `5cbafc5ee9239fc5e85d62b8fe61425ed9c0b4bedb8fc51ee568cd33d77b9d65` | `543d5775cf183473dd74a7cc4201a680efdd34d358d9487cc56d14b87350624b` |
| [TaperGlue4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TaperGlue4D.lean) | 65 | `312d4eb87d6d14f6fd0fb478ea07b4e7e75fa2c8d5b6df9280e5813a671c5ec5` | `85b0c4b16341eb11675b8f7d7c67cf05c973cdba529ae19ec32f913728183193` |
| [TaperSpec4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TaperSpec4D.lean) | 107 | `4344fcc95b079e3eea3cf5a4503e68ce256c1db239b1f2815588fcac1c935e42` | `1f0a276e07e51d58b9f6ddf6410c72225c85778770d1a2fcd18345d00ceb81df` |
| [TransitionBand4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransitionBand4D.lean) | 66 | `dd7ccb1b023c050b36534381d85295bcbb1f5fc8b95254d9b40cb0ea534a7076` | `012de7359bd79e7a9f842ab640977cf0d72a563bb8acd08d3522a5adab0f9c4d` |
| [VerticalSlab4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_VerticalSlab4D.lean) | 203 | `e60a9d163c399f3f0c2a2e8509fe240990489ea41418003124fa7f8347087320` | `cdeecee26960d4f1ff8d4ba64257969129a21f8552f64cc9b1be3bdc16ece3dc` |
| [WireChildA4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_WireChildA4D.lean) | 217 | `b3cede31a5c5a1b7b8b67b5a9a93aa928d11239b3965c45702bf5a9d30d424b7` | `87d8af8a15697c9b3d3e12695846acb8c60ab839ac87cd027450b46472efe7ea` |

Read-only sibling inputs central to the obstruction and the clean-meridian alternative are identified below. These belong to their respective lanes.

- [Cdx25P1_33_VerticalSlabObstruction4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_33_VerticalSlabObstruction4D.lean) — source `ea817eebed3542cd564d2d2bffdd99dfd3cc3bc3c6e767ea2e457ba29e4ee90c`, built module `4bbdba5a84eaf0ba836a34c701cfaccd038c150acf2eb50d1d40f51b9c2a608a`.
- [CaseASep_05_DirectV3AndSharpPushoff4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CaseASep_05_DirectV3AndSharpPushoff4D.lean) — source `c4fc6652499b7816a82781aea3edbae30b9392706f4725af25cc9f26b931b9ec`, built module `857caaa31086048188b37ad399b997c2b479f80522392daa30c3c5fde5667b3f`.
- [R2B_09C_CloseChildAConcrete4D](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_R2B_09C_CloseChildAConcrete4D.lean) — source `add0350f0f9a9af8b6c35adcbbf340af212b10d1fcda9924043c3786417a30f7`, built module `425b11b09cdbdbf70279feae7e7d064b23888aa77fdd3fa8d306fab54ea821ad`.

## Verbatim theorem checks

The blocks reproduce each owned target’s `#print axioms` messages from its Lake trace, preserving source locations and line breaks.

### ApproximateMeridians4D

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ApproximateMeridians4D.lean:171:0: 'Poincare4DModern.Core.cdxAstra25_base_hit_displacement' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ApproximateMeridians4D.lean:172:0: 'Poincare4DModern.Core.cdxAstra25_clean_meridians_iff_continuously_approximable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ApproximateMeridians4D.lean:173:0: 'Poincare4DModern.Core.cdxAstra25_transported_prepared_point_clear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_ApproximateMeridians4D.lean:174:0: 'Poincare4DModern.Core.cdxAstra25_candidate_of_transported_approximations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### CleanChoice4D

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CleanChoice4D.lean:116:0: 'Poincare4DModern.Core.CdxAstra25CleanMeridians' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CleanChoice4D.lean:117:0: 'Poincare4DModern.Core.CdxAstra25CleanChoicePred' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CleanChoice4D.lean:118:0: 'Poincare4DModern.Core.CdxAstra25CleanSeparatorRepair' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CleanChoice4D.lean:119:0: 'Poincare4DModern.Core.cdxAstra25_sub24_selected_of_clean_choice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CleanChoice4D.lean:120:0: 'Poincare4DModern.Core.cdxAstra25_sub24_clean_choice_of_repair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CleanChoice4D.lean:121:0: 'Poincare4DModern.Core.cdxAstra25_sub2V3_of_clean_choice_local_taper_meridians' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CleanChoice4D.lean:122:0: 'Poincare4DModern.Core.cdxAstra25_sub2V3_of_clean_repair_local_taper_meridians' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### CoreControl4D

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CoreControl4D.lean:116:0: 'Poincare4DModern.Core.cdxAstra25_relative_frame_control_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_CoreControl4D.lean:117:0: 'Poincare4DModern.Core.cdxAstra25_innerCandidate_of_controlled_core_and_collar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### EntryBody4D

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EntryBody4D.lean:275:0: 'Poincare4DModern.Core.cdxAstra25_exists_wideBody_with_clear_straight_tails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EntryBody4D.lean:276:0: 'Poincare4DModern.Core.cdxAstra25_straight_entry_body_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EntryBody4D.lean:277:0: 'Poincare4DModern.Core.cdxAstra25_entry_body_of_compact_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### EntryCutoff4D

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EntryCutoff4D.lean:54:0: 'Poincare4DModern.Core.cdxAstra25_entry_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### EntryGap4D

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EntryGap4D.lean:131:0: 'Poincare4DModern.Core.cdxAstra25_entry_vertical_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EntryGap4D.lean:132:0: 'Poincare4DModern.Core.cdxAstra25_middle_entry_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EntryGap4D.lean:133:0: 'Poincare4DModern.Core.cdxAstra25_outer_entry_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_EntryGap4D.lean:134:0: 'Poincare4DModern.Core.cdxAstra25_exists_outer_entry_clear_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### FactoryCriterion4D

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_FactoryCriterion4D.lean:122:0: 'Poincare4DModern.Core.cdxAstra25_innerCandidate_of_obstacle_inclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_FactoryCriterion4D.lean:123:0: 'Poincare4DModern.Core.cdxAstra25_innerCandidate_iff_base_preserving_separator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_FactoryCriterion4D.lean:124:0: 'Poincare4DModern.Core.cdxAstra25_factory_iff_injective_separator_choice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### InnerGeometry4D

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_InnerGeometry4D.lean:269:0: 'Poincare4DModern.Core.cdxAstra25_inner_corner_escape' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_InnerGeometry4D.lean:270:0: 'Poincare4DModern.Core.cdxAstra25_uniform_inner_raw_clearance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_InnerGeometry4D.lean:271:0: 'Poincare4DModern.Core.cdxAstra25_clean_chart_inner_escape' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_InnerGeometry4D.lean:272:0: 'Poincare4DModern.Core.cdxAstra25_canonical_inner_leaves_corner4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### LocalTaper4D

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_LocalTaper4D.lean:587:0: 'Poincare4DModern.Core.cdxAstra25_modelTaper_of_local_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### LocalTaperHandoff4D

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_LocalTaperHandoff4D.lean:102:0: 'Poincare4DModern.Core.cdxAstra25_literal_childA_of_local_taper_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_LocalTaperHandoff4D.lean:103:0: 'Poincare4DModern.Core.cdxAstra25_round1_of_local_taper_and_direct_meridians' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_LocalTaperHandoff4D.lean:104:0: 'Poincare4DModern.Core.CdxAstra25SelectedLocalTaperMeridians' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_LocalTaperHandoff4D.lean:105:0: 'Poincare4DModern.Core.cdxAstra25_sub2V3_of_inner_candidate_local_taper_meridians' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### SeparatedPushoff4D

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SeparatedPushoff4D.lean:138:0: 'Poincare4DModern.Core.cdxAstra25_normal_graph_hit_in_open' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SeparatedPushoff4D.lean:139:0: 'Poincare4DModern.Core.cdxAstra25_MB1_graph_hits_Zcore_of_meridian_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_SeparatedPushoff4D.lean:140:0: 'Poincare4DModern.Core.cdxAstra25_MB1_parallel_subcap_hits_Zcore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### TaperGlue4D

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TaperGlue4D.lean:64:0: 'Poincare4DModern.Core.cdxAstra25_glue_taper' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### TaperSpec4D

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TaperSpec4D.lean:105:0: 'Poincare4DModern.Core.CdxAstra25TaperInputs' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TaperSpec4D.lean:106:0: 'Poincare4DModern.Core.CdxAstra25TaperSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### TransitionBand4D

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransitionBand4D.lean:65:0: 'Poincare4DModern.Core.cdxAstra25_taperSpec_of_transition_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### VerticalSlab4D

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_VerticalSlab4D.lean:196:0: 'Poincare4DModern.Core.CdxAstra25SelectedTaperMeridians' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_VerticalSlab4D.lean:197:0: 'Poincare4DModern.Core.cdxAstra25_sub2V3_of_inner_candidate_taper_meridians' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_VerticalSlab4D.lean:198:0: 'Poincare4DModern.Core.cdxAstra25_selectedV2_iff_no_punctures' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_VerticalSlab4D.lean:199:0: 'Poincare4DModern.Core.cdxAstra25_no_punctures_iff_generic_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_VerticalSlab4D.lean:200:0: 'Poincare4DModern.Core.cdxAstra25_r2b_meridians_iff_selected_no_punctures' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_VerticalSlab4D.lean:201:0: 'Poincare4DModern.Core.CdxAstra25CaseAToNoPunctures' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_VerticalSlab4D.lean:202:0: 'Poincare4DModern.Core.cdxAstra25_r2b_provider_iff_no_punctures' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### WireChildA4D

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_WireChildA4D.lean:211:0: 'Poincare4DModern.Core.CdxAstra25SelectedR2BMeridians' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_WireChildA4D.lean:212:0: 'Poincare4DModern.Core.cdxAstra25_sub2V3_of_inner_candidate_r2b_meridians' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_WireChildA4D.lean:213:0: 'Poincare4DModern.Core.cdxAstra25_wideChildA_of_literal' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_WireChildA4D.lean:214:0: 'Poincare4DModern.Core.cdxAstra25_round1_of_r2bV2_and_direct_meridians' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_WireChildA4D.lean:215:0: 'Poincare4DModern.Core.cdxAstra25_oppositeTransition' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_WireChildA4D.lean:216:0: 'Poincare4DModern.Core.cdxAstra25_exists_wideBody_with_r2b_entries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
