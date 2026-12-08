# V3B endgame verification record

**The unconditional theorem `Poincare4DModern.Core.hP1A_v3` remains open.** The kernel-checked endpoint is `Poincare4DModern.Core.cdxAstraV3B_hP1A_v3_of_v3b_supply`, whose argument is `CdxAstraV3BControlledSupply`. It requires one Stage-2 family with a bare round-one V2 witness and the branchwise chart and path conditions. The requested zero-assumption declaration was not established.

## Current verification

The first workspace timestamp observed during this run was 08:59:18 GMT+8 on December 8, 2026. The requested cutoff was 08:37 GMT+8. The checks below were completed after the cutoff.

- Module 02D gives pairwise disjoint, locally finite crossing charts for all selected self and distinct crossings. In each chart, membership in the union of all original cap cores is equivalent to membership in the two model planes.
- Modules 02Q and 02R make local changes on disjoint disks in the source, including multiple disks on the same immersed cap. Module 02S gives paths from the selected hits to the assigned donor poles within the prescribed room, clear of the Stage-3 obstacle and the source attaching region.
- Module 02T moves every selected center to an assigned pole, fixes the entire retained-partner normal fiber and separates the two original parameter values at each hit. Its range has the required diameter and local finiteness.
- Module 02U moves two flanks of every selected crossing to their respective bank poles on one cap per branch. In this construction the flank supports leave the original crossing parameter and its retained partner fixed.
- Module 02V places the two-flank caps, wall-clear thinned donors, both top caps and the disjoint exterior annuli on the same selected input. On the full attaching region it identifies the two ends of each annulus in neck and pole coordinates. The annuli avoid the full top framings and every thinned donor body.
- Modules 02W0 and 02W move the center and both flanks on the same cap per branch. All relocated centers are pairwise distinct and avoid every original cap core, the entire B wall and every Stage-1 thickening. Both flanks land at the two prescribed donor poles. The outer collars and retained-partner fibers are fixed. The result applies to the banks chosen in 02V. These assertions control specified source parameters. Injectivity on the rest of each punctured cap remains open.
- Module 02X glues the actual receiving collar to each assigned thinned donor. The resulting punctured torus is smooth and injective, has the prescribed full inner face, and preserves both basis framings. The result has piece-diameter control and avoids every Stage-1 body and the full cap-boundary union.

## Remaining geometric proof

For an inhabited puncture selection, the Stage-2 constructor still needs actual sheet-aware finger maps, injectivity after the flank disks are excised, disjointness from retained sheets and other fingers, and equality of the moved source and assigned donor collar maps on the entire framed attachment. A pole-center equation together with the two tube-end formulas leaves the source-to-tube and tube-to-donor identifications to prove. The resulting stage must carry both the V2 witness and the chart conditions used by Pass 2.

The exterior annulus is disjoint from the entire thinned donor, including its rim. Joining its base-chart end to the donor receiving collar therefore requires another geometric construction. The source smoothing theorem also requires full rim equality, collar injectivity and disjointness. The wall reframing theorem requires agreement of the modified core with its wall model on a neighborhood and clearance elsewhere. [Source seam](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub24_08A_AnnulusToDonorTorusGlue4D.lean) · [Wall-model hypotheses](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwBBPush_04_MultiPatchRealWallReframe4D.lean)

These obligations appear as `W_step`, `hStep_eq`, `hStep_inj`, `hStep_off_old`, `hStep_pw` and `hseam_glue` in `swMultiGlue02_fin_twoFlank_stage_and_v3bStagePaths`. The empty-selection case has already been discharged. The compiled equivalence `cdxSolUltra_enriched_supply_iff_nonemptySelection` identifies the remaining supply on this route as `CdxSolUltraNonemptySelectionSupply`. [Stage-2 constructor](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_02_TwoFlankMultiBranchV3B4D.lean) · [Supply equivalence](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_03D_EmptySelectionControlledSupply4D.lean)

The compiled receiver-joining theorem takes `hSeam` on every point of the attaching region. The compiled mixed-branch constructor takes a grope on each branch with a nonempty puncture set, pairwise disjoint bodies, and clearance of each open cap from other bodies. Those hypotheses are still open for the cap family constructed here. [Receiver seam](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_SwRSplice_01C_SeamOpenAnd02F1Receiver4D.lean) · [Mixed-branch constructor](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_03G_MixedDirectControlledAssembly4D.lean)

## Current module digests and axioms

Checked 18 theorem axiom prints in 13 target traces. Every theorem below printed exactly `[propext, Classical.choice, Quot.sound]`. Each target trace contains zero warnings and zero errors. The digests are SHA-256. The 28 archived source and compiled module pairs and all 45 archived axiom entries were also rechecked.

### 01B5_StagePathSupplyToHP1A_4D

[Lean source](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01B5_StagePathSupplyToHP1A_4D.lean)

- Source `c4109015a28187ad7b7dba21508a3d249b5d7e493aeb67ca830ae8a727f7affe`
- Compiled module `c1e629ddc00690dcd94c700e9aac6e29554099ffc127e2dc7ad8bb90ca81c76e`
- `Poincare4DModern.Core.cdxAstraV3B_hP1A_v3_of_controlled_supply`
- `Poincare4DModern.Core.cdxAstraV3B_hP1A_v3_of_v3b_supply`

### 02D_ActualSelectedCrossingCharts4D

[Lean source](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02D_ActualSelectedCrossingCharts4D.lean)

- Source `f2aa6afdff8f0b97671aa10cc946ab0318a102c9856877701b8ed06b82d5bad6`
- Compiled module `18b405a650106fad87d0e2fe55c3ae1b5eab3a993359a708079900636e43831d`
- `Poincare4DModern.Core.cdxAstraV3B_simultaneous_selected_clean_charts`
- `Poincare4DModern.Core.cdxAstraV3B_actual_selected_clean_chart`

### 02G_CountableExteriorTubeFamily4D

[Lean source](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02G_CountableExteriorTubeFamily4D.lean)

- Source `cca92500472f16637a0fbffe7de889abb907a9f4d4e595cd273a088bc7236642`
- Compiled module `420821cbf29e27f1daf06eedac83229cc7741ae7ac85547a261e02f48c54cb2c`
- `Poincare4DModern.Core.cdxAstraV3B_disjoint_halfway_exterior_tubes`

### 02G1_AssignedDisjointExteriorTubes4D

[Lean source](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02G1_AssignedDisjointExteriorTubes4D.lean)

- Source `f39570267787e82ba7245673240f364f00385de3f8b830844ca23c84f2dce4e3`
- Compiled module `d50f33d3163927191b07a9efad50c3966df41e9e46a7d3b894797c964f06c786`
- `Poincare4DModern.Core.cdxAstraV3B_assigned_disjoint_exterior_tubes`

### 02Q_ThinSimultaneousSourcePush4D

[Lean source](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Q_ThinSimultaneousSourcePush4D.lean)

- Source `619a4eb0fe353f7fcc1a861f1c2c847efff11d05cea1f84b533728040bb4994b`
- Compiled module `547b5396566d8b059b2d4e8fa8f0948de2664b83279300e965328a40fbd95bfc`
- `Poincare4DModern.Core.cdxAstraV3B_source_push_of_core_annuli`

### 02R_SimultaneousGuidedTransfers4D

[Lean source](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02R_SimultaneousGuidedTransfers4D.lean)

- Source `438237e74d34a247885935287b7b3918531fdf47e64eab2d69462085c54c216b`
- Compiled module `aa5648625d6d29be2273f883aa6af7b40c5445b0bfce8fcea747bc7cc5621b85`
- `Poincare4DModern.Core.cdxAstraV3B_guided_transfers_in_source_disks`
- `Poincare4DModern.Core.cdxAstraV3B_simultaneous_guided_transfers`

### 02S_ActualDonorPolePaths4D

[Lean source](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02S_ActualDonorPolePaths4D.lean)

- Source `a3d1f1715be0d5c6fcbb2e6d74383ab20b0857c5f81a1aedd08c1d2a18cf8bd2`
- Compiled module `5ca0484d5dae634fc35a9d25e1df3b35f8623ac2efcc6976ccfeeed05d0db3da`
- `Poincare4DModern.Core.cdxAstraV3B_distinct_path_to_assigned_pole`
- `Poincare4DModern.Core.cdxAstraV3B_path_to_assigned_pole_in`
- `Poincare4DModern.Core.cdxAstraV3B_path_to_assigned_pole`

### 02T_SelectedPoleTransfers4D

[Lean source](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02T_SelectedPoleTransfers4D.lean)

- Source `46307645820ea657943f61644410c10881a578e2b53fd706e58956a13d45a382`
- Compiled module `5e2070189442d08df87460662d12c524f0300282f7639d1bf0a4fea01f645673`
- `Poincare4DModern.Core.cdxAstraV3B_selected_pole_transfers`

### 02U_TwoFlankSelectedPoleTransfers4D

[Lean source](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02U_TwoFlankSelectedPoleTransfers4D.lean)

- Source `e046da0c28fefc9b6bebd413693237ab017450b0ee2498f2cdad4504df17cb77`
- Compiled module `079c4615aa54ceefb2622f717c87cfd123edfc5c922fcff2de6ea4e89dcfb352`
- `Poincare4DModern.Core.cdxAstraV3B_two_flank_selected_pole_transfers`

### 02V_CappedFlanksAndFramedTubes4D

[Lean source](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02V_CappedFlanksAndFramedTubes4D.lean)

- Source `92169dc8b2efb19dfd63ef12b97c61d041629c89dc2f995aa83cd9a024dc6fc3`
- Compiled module `df525b7120a636be521575f99e738121fabeeed67b690913ead4c67a9d54f8d4`
- `Poincare4DModern.Core.cdxAstraV3B_capped_flanks_with_framed_tubes`

### 02W0_ClearCenterTarget4D

[Lean source](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02W0_ClearCenterTarget4D.lean)

- Source `453bf0ace87b2614548a6e3980442ea4fbfbfb66b4dba1a4bd142199d1e5a085`
- Compiled module `b8ade210b2ae0e5e29c3498dad02c9aa4f1baccbba9727bba04527083b73838b`
- `Poincare4DModern.Core.cdxAstraV3B_clear_center_target`

### 02W_ThreeSiteSelectedTransfers4D

[Lean source](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02W_ThreeSiteSelectedTransfers4D.lean)

- Source `cbbdab10a14669cdd5b2925ab75ce9545071e06143aacf3508137e8a689fec51`
- Compiled module `493baca6e33c2530a0b4815ba580f99e0c2da55a8b05e976c81a94dfc336e493`
- `Poincare4DModern.Core.cdxAstraV3B_three_site_selected_pole_transfers`

### 02X_AbsorbedAssignedReceivingCollar4D

[Lean source](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02X_AbsorbedAssignedReceivingCollar4D.lean)

- Source `a1a69d60e26534f48a150dca8211d255b046e41b325fa1430e22278bcc725b8b`
- Compiled module `1031faa3a0c8e434503221d9300e13b2f2ed602bd17f8ffe7875f363d40f6ead`
- `Poincare4DModern.Core.cdxAstraV3B_absorbed_assigned_receiving_collar`

## Archived snapshot at 08:42 GMT+8

**Unconditional pillar open.** Snapshot taken 2026-12-08 08:42:12 +0800.

Lean verified `cdxAstraV3B_hP1A_v3_of_v3b_supply` with one geometric premise. That premise supplies a single Stage 2 family carrying both a round-one V2 witness and the stated chart conditions on every A and B branch.

The frozen downstream chain runs from a Pass 2 disk move to a round-two tubed Whitney family, cap separation, the core update, and Sub4 through Sub6. The chart version uses clear tori and an outer collar, wall membership constant on closed normal fibers, and clear paths between good base points. The radial-pushout estimate is uniform over the closed normal fibers by compactness.

Two disjoint donor banks are available on the original puncture selection. A finger move at a self-hit must distinguish the two source parameters. A single ambient diffeomorphism postcomposed with the entire cap preserves their equality. The remaining construction must realize simultaneous two-hit moves and match their full framed ends to the exterior tubes and reserved donors on the same Stage 2 branches, with the required clearance and top-cap identities.

A verified donor tube in module 02C ends on an exterior meridian of the retained raw base. Its pole-center equality and meridian-circle equations leave an additional full-framing splice obligation. The prepared branches must also satisfy pairwise clearance and the top-cap conditions, including compatibility at the parked main cores.

Module 02F1 constructs the same two donor banks and assigned exterior tubes on a separator that also supplies the 1/512 shell bound and the inner main-core self-transversality estimates. These conditions apply to the prepared separator before the required global framed splice.

Module 01H2 also gives the pillar from a bare V2 witness with finitely many localized wall charts on those same branches. The chart condition controls every closed normal fiber and requires paths in the complement of each local footprint.

## Kernel checks

The following 45 axiom-print entries are from 28 current build traces. Every listed declaration printed exactly `[propext, Classical.choice, Quot.sound]`. Every listed target trace contains zero warnings and zero errors. The source and module digests below identify the audited files.

## Sources awaiting a build at the 08:42 snapshot

- `BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02D_ActualSelectedCrossingCharts4D.lean`
- `BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02G_CountableExteriorTubeFamily4D.lean`
- `BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02Q_ThinSimultaneousSourcePush4D.lean`
- `BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02R_SimultaneousGuidedTransfers4D.lean`

## Verified modules

### 01A_LocalBaseSlides4D

Source [BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01A_LocalBaseSlides4D.lean](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01A_LocalBaseSlides4D.lean)

- Lean source SHA-256 `1c4ec9f28dfa4e026f2a58f87ddacc57c92513e23956e0c5078b23e8e22a53fe`
- Compiled module SHA-256 `62992f793850bd2019f68bb4be9fbc911f2cade8cd0bca988ad64f4b605ef45b`
- `Poincare4DModern.Core.cdxAstraV3B_baseSlide_of_clearRims`
- `Poincare4DModern.Core.cdxAstraV3B_baseSlide_off_finiteDiscs`

### 01B1_BoundedAttachSlice4D

Source [BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01B1_BoundedAttachSlice4D.lean](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01B1_BoundedAttachSlice4D.lean)

- Lean source SHA-256 `183292825be773784f736aac76a4769847edf646266f2c115d619dddbf319330`
- Compiled module SHA-256 `d6bf085dbd42999899f786979080cb14f3fba6ec47cfa35921ab3826c264ade1`
- `Poincare4DModern.Core.cdxAstraV3B_attach_slice_exit_bounded`

### 01B2_LocalSeamAnchors4D

Source [BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01B2_LocalSeamAnchors4D.lean](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01B2_LocalSeamAnchors4D.lean)

- Lean source SHA-256 `32147eaef80d570c342c82d08a279c9526fa8fc6196ead785de3f514df75092f`
- Compiled module SHA-256 `cdfd106649ec8acc17b87a353552d5df044d42ed4eaf839026fe9df14086557e`
- `Poincare4DModern.Core.cdxAstraV3B_GA_anchor_cap_nobB_of_orthoCap`
- `Poincare4DModern.Core.cdxAstraV3B_GA_anchor_cap_nobB`
- `Poincare4DModern.Core.cdxAstraV3B_GB_anchor_corridor_data_of_orthoCap`
- `Poincare4DModern.Core.cdxAstraV3B_GB_anchor_corridor_data`

### 01B3_TorusSlidesPastBaseDiscs4D

Source [BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01B3_TorusSlidesPastBaseDiscs4D.lean](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01B3_TorusSlidesPastBaseDiscs4D.lean)

- Lean source SHA-256 `2a033ca4123e4433bf4dac90f1502f09c10ae6f2bd395827bb0e50a9b37b027b`
- Compiled module SHA-256 `cbb5d541bfc935deef90c7da1a2ec2e012eb86bf0eae6877d9ce08f8aef182ac`
- `Poincare4DModern.Core.cdxAstraV3B_seamBaseSlide_of_clear_paths`
- `Poincare4DModern.Core.cdxAstraV3B_torusSlide_of_clear_paths`

### 01B4_CapDataOffBaseDiscs4D

Source [BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01B4_CapDataOffBaseDiscs4D.lean](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01B4_CapDataOffBaseDiscs4D.lean)

- Lean source SHA-256 `41353ab0c43621be5b663d18ea660baca63fb6f64d4928ef6ebdcfbc3858556c`
- Compiled module SHA-256 `1749306d37ef807ab9eb951dbb87d301ea310db154b1b7b6f3d125adb2b3d00f`
- `Poincare4DModern.Core.cdxAstraV3B_GA_all_caps_nobB_of_clear_paths`
- `Poincare4DModern.Core.cdxAstraV3B_GB_all_corridor_data_of_clear_paths`

### 01B5_StagePathSupplyToHP1A_4D

Source [BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01B5_StagePathSupplyToHP1A_4D.lean](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01B5_StagePathSupplyToHP1A_4D.lean)

- Lean source SHA-256 `c4109015a28187ad7b7dba21508a3d249b5d7e493aeb67ca830ae8a727f7affe`
- Compiled module SHA-256 `c1e629ddc00690dcd94c700e9aac6e29554099ffc127e2dc7ad8bb90ca81c76e`
- `Poincare4DModern.Core.cdxAstraV3B_hP1A_v3_of_controlled_supply`
- `Poincare4DModern.Core.cdxAstraV3B_hP1A_v3_of_v3b_supply`

### 01C2_ExposedWallOnePass4D

Source [BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01C2_ExposedWallOnePass4D.lean](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01C2_ExposedWallOnePass4D.lean)

- Lean source SHA-256 `88ba06f39f7798961d8188feefe6cb04d32da2dfdc569f86cc90c8efbfa9ec5d`
- Compiled module SHA-256 `3c864487076744a1111068d658c041ce6d781772621cf19b5af7976b8df9d273`
- `Poincare4DModern.Core.cdxAstraV3B_pushdown_one_of_frontier_clearance`
- `Poincare4DModern.Core.cdxAstraV3B_onePass_of_frontier_clearance`

### 01C_LocalWallClear4D

Source [BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01C_LocalWallClear4D.lean](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01C_LocalWallClear4D.lean)

- Lean source SHA-256 `7622effbf40499da78423e769c5ee5c7cb43d75a9de439de9fe7c28fb8eab83b`
- Compiled module SHA-256 `90af15d3855c0a8ab2c4d5dde5fad9433dd6b3182aa225da7beec86fe2636fc3`
- `Poincare4DModern.Core.cdxAstraV3B_clear_chart_ball_of_radial_wall`
- `Poincare4DModern.Core.cdxAstraV3B_clear_finite_flat_wall_balls`

### 01D0_CompactFiberBuffer4D

Source [BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01D0_CompactFiberBuffer4D.lean](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01D0_CompactFiberBuffer4D.lean)

- Lean source SHA-256 `b0b23a5c4569c7a3473eed871664138f231e3301bf4386db71a2d41c72c15c59`
- Compiled module SHA-256 `fa77ba1bbdf6191b176f0f9c9a85d1c79ed546874a0a32752d6cc9973ff07c7e`
- `Poincare4DModern.Core.cdxAstraV3B_compactFiberBuffer`

### 01D_BaseRadialCollar4D

Source [BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01D_BaseRadialCollar4D.lean](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01D_BaseRadialCollar4D.lean)

- Lean source SHA-256 `38a87a7d2d78a1a0abdcc88f8356b5bfa6f4db57f55ee600693aa9995d3a3ae9`
- Compiled module SHA-256 `4d8b3786fd93eae9816899bbf777623156d14098f13ae6a77d396ace07147bc3`
- `Poincare4DModern.Core.Sub32Asm.cdxAstraV3B_baseWallCollar`

### 01E_TransverseHitCollars4D

Source [BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01E_TransverseHitCollars4D.lean](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01E_TransverseHitCollars4D.lean)

- Lean source SHA-256 `55dce4301666d725accf6bf5739540d5a59fcb552315f447f0e5a159855ce3fc`
- Compiled module SHA-256 `2e2f406c953b2c088ace1ae2e5f8ca5deb442ce5908be1dfd2e859619d613906`
- `Poincare4DModern.Core.Sub32Asm.cdxAstraV3B_baseHitWallData`
- `Poincare4DModern.Core.Sub32Asm.cdxAstraV3B_torusWallCollar`

### 01F_BaseWallOnePass4D

Source [BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01F_BaseWallOnePass4D.lean](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01F_BaseWallOnePass4D.lean)

- Lean source SHA-256 `d9399ce133c4d490abf627b5559ad6c2d54e4482b4d0e29ac0fc5fd5f994271a`
- Compiled module SHA-256 `5835fd8defcd3a20a13a909d04aca3c39190b0c719b8d51cc94b93d413109b64`
- `Poincare4DModern.Core.Sub32Asm.cdxAstraV3B_onePass_baseWalls`

### 01G1_MixedNearBranches4D

Source [BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01G1_MixedNearBranches4D.lean](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01G1_MixedNearBranches4D.lean)

- Lean source SHA-256 `cc3a8a11b468c808137315188e274ec6939232fac9ffca777adf85654e707599`
- Compiled module SHA-256 `526d0a0f8c29df619a9c5a1c12403003f851b1ba0d61286dfd78bf692b0ccf9f`
- `Poincare4DModern.Core.CdxAstraV3B.nearFamily_exists`

### 01G2_MixedBranchPass2_4D

Source [BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01G2_MixedBranchPass2_4D.lean](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01G2_MixedBranchPass2_4D.lean)

- Lean source SHA-256 `8c2afd72416018070d89e7ffe0b1b15d3ff8c58bb1112427ca1f89f9adf48b27`
- Compiled module SHA-256 `03c5a46bbc7a1ca6ef348c9455066cbff87f2684562e97b8a5803cff8cd0dd75`
- `Poincare4DModern.Core.CdxAstraV3B.pass2_of_branch_geometry`

### 01G3_StrictCapsOffWall4D

Source [BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01G3_StrictCapsOffWall4D.lean](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01G3_StrictCapsOffWall4D.lean)

- Lean source SHA-256 `cd78f05ffaed4e78efb8eb315422f413e094121e837ab2af2b62de246655dd45`
- Compiled module SHA-256 `e5ea22d9891fadd3886f53b2dba7b26379f39d167031640623024d82e9b4ad4c`
- `Poincare4DModern.Core.CdxAstraV3B.ga_strict_caps`
- `Poincare4DModern.Core.CdxAstraV3B.gb_strict_corridors`

### 01G4_ConstantCapCorridor4D

Source [BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01G4_ConstantCapCorridor4D.lean](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01G4_ConstantCapCorridor4D.lean)

- Lean source SHA-256 `721962b7e7988655602443ff975abadac7957e8c0068c529b486dbfa6b36b4d0`
- Compiled module SHA-256 `7f43119c284b5d238d270511634c380854c877b6efc9c03ea02cb5ef26058ed1`
- `Poincare4DModern.Core.CdxAstraV3B.base_rim_avoids_closed`
- `Poincare4DModern.Core.CdxAstraV3B.torus_rim_avoids_closed`
- `Poincare4DModern.Core.CdxAstraV3B.constant_cap_corridor`

### 01G5_StagePathsToPass2_4D

Source [BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01G5_StagePathsToPass2_4D.lean](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01G5_StagePathsToPass2_4D.lean)

- Lean source SHA-256 `61f6aa8ff99abb549eecabfe2f6df20013dcb8a1e90235ffe245f05d513784d9`
- Compiled module SHA-256 `ee003b7b7500559187e694a8e2617b7025a80badb43c57b0fc85a1ffa0993ad3`
- `Poincare4DModern.Core.CdxAstraV3B.pass2_of_stagePaths`

### 01H1_BranchGeometryFromLocalWallCharts4D

Source [BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01H1_BranchGeometryFromLocalWallCharts4D.lean](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01H1_BranchGeometryFromLocalWallCharts4D.lean)

- Lean source SHA-256 `30ddde5ec2fc961fd4c55fcab1c0f7e348f25931dc4061939471f49f5c2f691f`
- Compiled module SHA-256 `021e4ba6b136c60951a162a6d95aa76b66f1e0a025ad5c23278bf037699cb76f`
- `Poincare4DModern.Core.cdxAstraV3B_stagePaths_of_local_wall_charts`

### 01H2_FiniteWallChartsToHP1A_4D

Source [BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01H2_FiniteWallChartsToHP1A_4D.lean](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01H2_FiniteWallChartsToHP1A_4D.lean)

- Lean source SHA-256 `9d01b27f4be2f1ecb21909345ebabe52bba9356606e586b726134cb5697d6a14`
- Compiled module SHA-256 `b8c2b77899aeabb3aea60ecbb11bd4dd42194db2f3b17e3ee37047d3e1920c7d`
- `Poincare4DModern.Core.cdxAstraV3B_hP1A_v3_of_finite_wall_charts`

### 01H_FiniteWallRooms4D

Source [BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01H_FiniteWallRooms4D.lean](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01H_FiniteWallRooms4D.lean)

- Lean source SHA-256 `c7e789abe3bc85ccb62cb0ef31ea33af9842ee05ff90b87a19f314a761ed0759`
- Compiled module SHA-256 `13977e8eb078bc69047022213541e0e3d7da9385acb73b8e93d54a8edfdb1cb6`
- `Poincare4DModern.Core.cdxAstraV3B_joinedIn_off_local_walls`

### 01_V3BSub32ToHP1A_4D

Source [BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01_V3BSub32ToHP1A_4D.lean](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01_V3BSub32ToHP1A_4D.lean)

- Lean source SHA-256 `2007ec1a0bb10d0a9dd5e64a78e6a3a2b64a43db301f62fec22fb7b067db2f58`
- Compiled module SHA-256 `e5751c4282600f69a5f1f1b35b395a5a0f6b306803a0ebc4e83b907547010894`
- `Poincare4DModern.Core.cdxAstraV3B_hP1A_v3_of_pass2_supply`
- `Poincare4DModern.Core.cdxAstraV3B_pass2_of_topFraming_disjoint`
- `Poincare4DModern.Core.cdxAstraV3B_finWhitney_of_pass2`
- `Poincare4DModern.Core.cdxAstraV3B_hP1A_v3_of_v3b_supply_and_pass2`

### 02A_RawExteriorBaseAnnulus4D

Source [BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02A_RawExteriorBaseAnnulus4D.lean](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02A_RawExteriorBaseAnnulus4D.lean)

- Lean source SHA-256 `ed6d9b4c78b9491960129a6234979d73440d84f1156b88d772276f9fde645d65`
- Compiled module SHA-256 `a101f68303399855e04ae0312472cd111710c3e2ccb182929bf611593dcb985d`
- `Poincare4DModern.Core.cdxAstraV3B_raw_base_annulus`

### 02B_NeckToDonorFibre4D

Source [BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02B_NeckToDonorFibre4D.lean](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02B_NeckToDonorFibre4D.lean)

- Lean source SHA-256 `a0f18ab02a6f93b579545a52f2c61f48f861254f7280ffc8efcae9c2f224f546`
- Compiled module SHA-256 `6b588a5cde307d0198caf6e9a6bfbec61051986e91d3fd139c91aeb21377a0ec`
- `Poincare4DModern.Core.cdxAstraV3B_halfway_neck_to_retained_fibre`

### 02C_AssignedExteriorDonorTubes4D

Source [BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02C_AssignedExteriorDonorTubes4D.lean](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02C_AssignedExteriorDonorTubes4D.lean)

- Lean source SHA-256 `0ec3d8de8655b022cf185242ccfebd9e61ee523c3955e5fc81982240691995b1`
- Compiled module SHA-256 `6a5dd686b5fc098f1a715d72608fcb694e9c8c1c5109a311098b142ffaf429ce`
- `Poincare4DModern.Core.cdxAstraV3B_prepared_two_donors_with_exterior_tubes`

### 02E_DisjointSelectedCrossingRooms4D

Source [BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02E_DisjointSelectedCrossingRooms4D.lean](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02E_DisjointSelectedCrossingRooms4D.lean)

- Lean source SHA-256 `bf526401fb0da5c54d96df91e3c89916dd36fa11ea3f0db901b639fefc102c07`
- Compiled module SHA-256 `439c751bc5c579ea465ca9c144166a0e1bd77a6b463b9328e4d0fc79f07b7861`
- `Poincare4DModern.Core.cdxAstraV3B_disjoint_selected_crossing_rooms`

### 02F1_EnrichedDonorTubes4D

Source [BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02F1_EnrichedDonorTubes4D.lean](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02F1_EnrichedDonorTubes4D.lean)

- Lean source SHA-256 `1e30e7a130063b0124f3089bc30cb0c349a563daa9862b859f0508f68772ed51`
- Compiled module SHA-256 `473065e0fba33534ccd00e0371c8c5e0b936ffadd65ab856962523e35ba242bd`
- `Poincare4DModern.Core.cdxAstraV3B_enriched_prepared_two_donors_with_exterior_tubes`

### 02P_MultiSheetSourcePush4D

Source [BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02P_MultiSheetSourcePush4D.lean](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02P_MultiSheetSourcePush4D.lean)

- Lean source SHA-256 `83b3ac6c4a087c7e44bcb49630f5006131add6a478ec2f41ff772e95ac882062`
- Compiled module SHA-256 `733030e590df796f71d42c4544bf9809f5eff22a0fd69fe8d1fb723eda66cec1`
- `Poincare4DModern.Core.cdxAstraV3B_simultaneous_source_patches`

### 02_TwoHitFingerPushAndExteriorDonor_4D

Source [BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02_TwoHitFingerPushAndExteriorDonor_4D.lean](../../../Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02_TwoHitFingerPushAndExteriorDonor_4D.lean)

- Lean source SHA-256 `9b4f45606cf09e0b98be8ff72f64b91ddc10dd61d41a67a7f903e1b27e3e5ada`
- Compiled module SHA-256 `161663cce488a28080656f32dc1178645c3358597ce3acbddd59fffad69fa64a`
- `Poincare4DModern.Core.cdxAstraV3B_donor_receiving_annulus`
- `Poincare4DModern.Core.cdxAstraV3B_two_donor_families`


## Deadline verification, 2026-12-08 GMT+8

The first clock check for this verification was at 08:42:57, after the 08:37 deadline. An independent read of the existing build records matched all 28 source hashes and all 28 compiled hashes above. The 45 recorded axiom lists each equal `[propext, Classical.choice, Quot.sound]`. The corresponding target logs contain zero warnings and zero errors.

The precise premise of `cdxAstraV3B_hP1A_v3_of_v3b_supply` is `CdxAstraV3BControlledSupply` (01B5, line 43). Its quantifiers require a single Stage-2 handoff with a V2 witness and `CdxAstraV3BStagePaths` on every branch. Those fields include constant wall membership across each closed normal fiber. The body-path witness in 01, line 44, records a collar and a slide. Its endpoint in 01, line 308, takes an additional Pass 2 hypothesis.

The conclusion of `cdxAstraV3B_enriched_prepared_two_donors_with_exterior_tubes` (02F1, line 25) supplies two donor families on one puncture selection. The endpoint equations of `CdxAstraV3BAssignedExteriorTube` (02C, line 47) identify a pole and two meridian circles. The remaining proof must match the full framed ends of the sheet-local moves and construct a Stage-2 handoff with the V2 and branchwise clearance proofs on that very handoff. No unconditional declaration or corresponding SHA-256 was available at verification.

### Endpoint build replay after the deadline

The first clock check for this run was 08:46:26 GMT+8. The required slot-wrapped Lake build of `CdxAstraV3B_01B5_StagePathSupplyToHP1A_4D` exited successfully and replayed the conditional endpoint. Its axiom list was `[propext, Classical.choice, Quot.sound]`. A separate check matched all 28 source and compiled SHA-256 pairs and all 45 named axiom lists against the target traces. Those traces contained zero target warnings and errors.

The compiled `SwRootWire_04` endpoint takes an enriched supply, and `SwAlphaBody_01` derives branch clearance from prescribed local patches. The checked modules still require the geometric construction producing a common Stage-2 handoff. The zero-assumption pillar remains open.

### Frozen V15 build check

At the first clock check for this audit, 08:49:06 GMT+8 on December 8, the deadline had passed. The 28 source and compiled SHA-256 pairs and 45 axiom lists above matched the on-disk artifacts. The slot-wrapped Lake build replayed the enriched donor theorem in 02F1 successfully.

The cached V15 implication exists at `Poincare4DModern/Accept/.direct/Poincare4DModern/Final/Frontier_Swarm_V15.olean`, SHA-256 `c6704b3c224557632d245497f5650e25ce8eb429f0abc92c589056b0856aff85`. A separate slot-wrapped `lake build Poincare4DModern.Final.Frontier_Swarm_V15` failed on unresolved import prefixes `UniverseActualPunctureSmoothing`, `OAIBridge` and `OAI`. The source of the cached implication explicitly takes `hP1A : Poincare4DModern.Core.hP1A_v3`. The checked Stage-2 producers still leave that premise open.

The compiled sibling theorem `Poincare4DModern.Core.cdxSolUltra_no_actual_self_hit_clear_by_one_sheet_ambient_push` in `CdxSolUltra_01`, line 88, isolates one self-hit issue. If the ambient support pulls back into the ball around the selected source parameter and the partner parameter lies outside that ball, the shared image is fixed. The theorem's trace prints `[propext, Classical.choice, Quot.sound]`. A source-local splice must distinguish the two parameters.

Module 02 also passed its individual slot-wrapped build with both standard axiom lists and zero target warnings. The compiled grope constructor `swAlphaBody03_realChart_height1Grope_stagePaths` makes the remaining seam condition explicit at `SwAlphaBody_03` line 463. Its hypothesis `hseam_glue` quantifies over every `p : attachingRegion` for each puncture.
