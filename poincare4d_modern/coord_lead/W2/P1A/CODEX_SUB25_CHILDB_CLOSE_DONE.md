# PARTIAL — CODEX_SUB25_CHILDB_CLOSE: exact framed retained-base segment on both concrete routes

**Status: OPEN, not a closure claim.** The literal `Extra05ESub25_ChildBCapFactory` is not established unconditionally; keep Sub2.5 at `k = 3`. No independent Claude gate is asserted. The frozen `V0CanonicalInv2V3`, literal factory, and target are unchanged. The auto-chain is not triggered.

## Interface audit

* In frozen `05E_04B_Assembly_4D.lean:923–946` the factory takes `Extra05EPunctureSelection G → ∀ (Body : Extra05ESub25BodyData G), Nonempty (Extra05ESub25ChildBData Body)`. In contrast the body constructor chooses a single body existentially. There is no link between that arbitrary body's `torusMap` or `bB` and the partner torus except metadata `target` and control/meeting envelopes. No shell parameters, exterior path, exact matching extension, or nontrivial meridian nullhomotopy are supplied.
* The problem is **not** global body closedness or lack of all lower clearance. For every literal Body, `cdx25B_body_union_clear_exact`, `cdx25B_body_union_clear_retBase`, `cdx25B_bB_clear_stage1` are proved. The separate compiled R2B lemma `r2b_bodyEnv_union_isClosed` establishes global closedness. The remaining missing geometry concerns continuation of the arbitrary B-boundary with the prescribed framing.
* `S31CSub25ConcreteShellBodySpec` in frozen S31C_04B0 adds specific `hbB_shell`, positive-time shell exit, the full radial/angle corridor and its control envelope. None is an argument of the literal factory. Its `hExit_sub_Vinj` covers strictly positive exit parameters, not the initial shell B seam: continuity across the actual endpoint requires a chart-domain condition or a separate matching argument. Its `hPath` does not include a smooth full-dimensional annulus through the retained base. The V2 interface adds seam-drop and sphere collar/arrival data. `ownProbe` is supplied in `V0Stage1ClearV3` (V0_03C2) but not an explicit input of the weaker frozen ChildB factory.
* The explicit model obstruction `cdx25B_modelB_requires_leave_torus_dom` shows a continuous disk extending the zero-normal B-basis circle must exit `torusThickOpenDom`: the second Euc2 coordinate has degree one on the boundary and must vanish in the disk. `cdx25B_no_childB_of_projection_barrier` is a conditional obstruction for the literal arbitrary body if such zeros are all forbidden. This is **not** a fully inhabited counterexample to the frozen universally quantified factory; no such counterexample is claimed.
* The read-only CdxUltra25_01 exterior path lemmas certify actual model/lifted **paths** and budgets, avoiding the original T0/T1, full bB and specified neck/slab, not a compatible thickened torus and framed annulus. Later CdxUltra25 sources are developing bumped shells; the present work does not impose the old pinched-shell expression on a replacement body. OAI locally finite pasting preserves relative boundaries and transversality when the support data exist; it does not supply an extension or a nullhomotopy of the arbitrary seam.

## Verified progress and integration

* `cdx25B_branchResolution` and `cdx25B_round1_of_joint_data` consume **one** concrete literal Body and its two literal child packages, with exact original V3 witness and scale budgets. The pointwise proof reuses private frozen helpers via Batteries.OpenPrivate (read-only) and factors the frozen assembly at its choice of Body; no changes to the frozen declarations.
* `cdx25B_sub25V3_of_joint_factory : Cdx25BJointBodyCapsFactory → V0Sub2_5_Stage2GropeResolution_V3` is the direct bridge bypassing the unrelated-body universal split. `cdx25B_sub25V3_of_concrete` combines the chosen concrete body+ChildA with the original S31C dual-sphere and meridian pieces. Both are **conditional**. In particular the new joint factory requires actual common witnesses on the stronger V3 clearance handed to the literal target.
* `cdx25B_gap_circle_mem_exit` and `cdx25B_exit_path_meet` show the entire first meridian circle is genuinely common to the exit and the frozen path (both partner types/reflections). `cdx25B_coreSlide_continuous` and `cdx25B_coreSlide_mem` give an explicit continuous family over all five legs, and `cdx25B_lifted_coreSlide` lifts it into the actual Spec chart with its body, Stage-1, external and exact-core clearance/budget.
* A path of core circles is not a smooth framed 4D annulus. The final construction still needs a punctured localized dual sphere and a regular annulus with exact attaching parameterization, smooth seam and all clearance. The independently compiled S31C gluing engine and pairing transport can be used once these genuine geometric witnesses are provided.

* `cdx25B_singleChildB_of_annulus` (original sphere with embedded half-collar facts), `cdx25B_singleChildB_of_exteriorAnnulus` (V2 sphere), and `cdx25B_childB_of_exteriorAnnuli` now prove the **literal** cap/ChildB package from the actual regular annulus geometry, including finite double points, all named clearances, exact inner transversality, original signs and `SwarmFilledPairing` with no extra scale loss. They use S31C_04B1's smooth gluer and exact scaling transport; no pinched-shell parametrization is needed by these gluing theorems.
* `cdx25B_dualSphere_on_body` and `cdx25B_dualSphereV2_on_body` discharge all input closedness and retained/dual/probe clearance fields of the respective sphere piece on any literal Body, using the stronger V3 Stage-1 handoff. They still take the corresponding sphere existence piece as a real hypothesis.
* `cdx25B_sub25V3_of_joint_exterior_annuli : Cdx25BJointExteriorAnnulusFactory → V0Sub2_5_Stage2GropeResolution_V3` is the shape-independent bridge for the new exterior-corridor shell route. It accepts one selected Body, its ChildA and all actual local sphere/annulus witnesses. This does not yet instantiate the CdxUltra25 construction; no completed compatible exterior body family is imported here.
* `cdx25B_meridianTubePiece_of_annulus` and `cdx25B_meridianTubePieceV2_of_annulus` reduce the exact original and extended S31C tube propositions to the concrete geometry of a regular annulus. The original needs the two outer-half-collar hypotheses that V2 records; the latter already has these. `cdx25B_sub25V3_of_concreteV2_annulus` joins body+ChildA, localized sphere and annulus directly into the literal V3 target.
* `cdx25B_exitCore_source`, `cdx25B_exitCore_positive_mem` and `cdx25B_exitCore_continuous` give a single continuous family starting on the exact zero-normal B attaching loop and immediately entering the frozen exit. `cdx25B_lifted_exit_core` lifts this exact departure with the additional explicit `Cdx25BExitStartInDom` condition (the original Spec does not record source membership of the open chart), and verifies all the positive-time clearances. The circle-parameter direction includes both partner/reflection cases.
* `cdx25B_exists_retainedBasePath` constructs paths through a finite punctured round disk by radial retraction of a two-segment path avoiding the centers. `cdx25B_basePath_to_sphere_hit` provides the actual inner-half retained base-coordinate path from any Stage-1 torus seam to `Sph.x_hit`. `cdx25B_exists_strict_retainedBasePath` supplies a uniform positive margin from all holes for any two strictly retained endpoints, using slightly enlarged disjoint holes. These are continuous base paths; the smoothing, full normal framing, and seam transitions for a regular annulus remain to be proved.

* `cdx25B_straightening_image_retained` proves the normal-preserving, box-supported straightening maps the full retained domain onto itself. `cdx25B_straightened_normal_outside_retained` proves that every admissible normal radius strictly greater than one in its injective extended chart lies outside the actual retained-base thickening. `cdx25B_straightened_normal_collar_clear` constructs a uniform positive outer radius around the entire straightened retained base, avoiding it and any prescribed closed obstacle already disjoint from it. This supplies the base radial clearance for the meridian continuation, but not yet the full annulus, crossing of the torus/base seam, or avoidance of all Stage-1 torus material at that seam.

## New continuation — Cdx25B_19..28 (19:57Z)

These are ten additional kernel-checked proof modules, not additional assumed geometric pieces. The previous interface audit remains valid. In particular genuine 4D annulus witnesses now exist for the **strict retained-base middle segment** and the **vertical sphere-arrival segment**, and a genuine smooth cap has been constructed at any smaller arrival radius. They do not yet form a single annulus from the actual B-shell attachment.

| Module | Verified contribution |
|---|---|
| `19_SmoothRetainedStrip4D` | `cdx25B_exists_smooth_retainedStrip`: uses the existing closed-disc avoidance theorem after rescaling; arbitrary finite pairwise separated round holes, globally smooth diffeomorphism, positive-width strip that extends past both distinct strict endpoints. |
| `20_StrictBaseCollar4D` | `cdx25B_straightening_strict`, `cdx25B_strict_base_disj_own_torus`, `cdx25B_strict_patch_exterior`: strict points stay strict under the normal-preserving straightening; exact base/torus intersection and chart injectivity show the whole strict retained patch is clear of its own tori. Compactness then gives one positive radial margin avoiding **every** Stage-1 thickening and any closed obstacle clear of that compact patch. |
| `21_BaseAnnulusCoordinates4D` | `cdx25B_baseAnnulus_regular` proves a full 4D smooth regular globally injective polar coordinate exchange (explicit smooth inverse on its image), mapping core radial coordinate to the planar strip, one framing coordinate to strip width, the other to normal radius. |
| `22_LiftedBaseAnnulus4D` | `cdx25B_lifted_base_annulus`: actual manifold annulus with open smooth domain, bijective chart derivative and global injectivity on the thick annulus, exact core circles over either strict endpoint, complete avoidance of all Stage-1 thickenings and sphere open framing plus a chosen closed retained-base-disjoint obstacle. |
| `23_ArrivalCoordinates4D` | `cdx25B_arrival_regular` and `cdx25B_arrival_boundary`: full 4D regular injective radial/normal exchange at the sphere with **exact full framing-map formulas** at both radii. |
| `24_ExactSphereArrival4D` | `cdx25B_exact_sphere_arrival`: for any `1 < R < 1 + Sph.ε_punc` on a supplied V2 sphere, realizes the sphere-side segment as an actual regular annulus with exact original puncture boundary at its inner seam and exact full vertical framing at radius `R` on its outer seam. Avoids all V2 arrival obstacles and sphere open framing; entire image fits in the original corner ball. |
| `25_ExtendedSphereCap4D` | `cdx25B_extended_sphere_cap`: actually glues the arrival annulus to `Sph.D_sph` with smoothing support in a specified open neighborhood `W` of the puncture seam. Produces a `SmoothCap4D` on the exact new vertical boundary at radius `R`, finite double points, full body/Stage-1 clearance, exact neck/slab core clearance, inner transverse hits and the original signed filled pairings at the native cap radius. |
| `26_SeamToSphereBaseAnnulus4D` | `cdx25B_base_annulus_near_seam_to_hit`: starts arbitrarily close to any chosen actual Stage-1 puncture seam, ends at the sphere hit, and automatically removes the entire literal Body union for **every** Body (including exterior-corridor shells). `cdx25B_base_annulus_in_control_room` keeps the whole annulus within any open control room containing the retained base, with the original strict diameter bound; in particular `Spec.U_mer` works using `hUmer_stage1`, and the same theorem is shape independent for exterior-corridor certified rooms. |
| `27_EndpointFramingGap4D` | `cdx25B_base_arrival_frames_need_turn`: formal proof that the particular two regular segments **cannot** be pasted by merely reparametrizing their common core circle. The base segment has variable normal radius `R + e*w₁`, whereas the vertical arrival boundary has constant radius `R`; for `w₁ ≠ 0` no point on the latter matches. This is a specific coordinate mismatch, not an obstruction to all meridian constructions. A smooth framing quarter-turn / reframe is essential. |
| `28_ControlledSphereArrivalCap4D` | `cdx25B_controlled_extended_sphere_cap`: for any literal Body with a supplied V2 sphere, uses the compact corner ball and the existing strict-control open-neighborhood lemma to choose `C_ball` with **the same native control radius**, intersects the Round-1 B-cap framing, and contains the extended cap range together with that framing. No scale loss or new body closedness hypothesis. All the exact boundary, finiteness, disjointness, transverse and pairing conclusions of 25 persist. This is the literal envelope format but not yet the ChildB attaching boundary. |

Read-only cross-lane audit: `Cdx25P1_11_ChildBEnvelopeObstruction4D` has a clean saved build trace for `cdx25p1_childB_envelope_near_MB1` and `cdx25p1_childBFactory_obstruction_of_remote_attachment`, proving a necessary 41/20 native-radius proximity property and a conditional remote-attachment obstruction. This is complementary to the projection obstruction, not an inhabited refutation of the literal factory. `OutCor_01_SmoothExteriorTube4D` is compiled and provides the smooth exterior coordinate tube; `Sub25Seal_01_ConcreteSub25Assembly4D` is compiled and contains the concrete-spec direct assembly. Neither supplies the final full framed ChildB annulus. No unverified declarations from the ongoing S31C raw sphere or torus-meridian construction are imported.

The latest read-only `SWARM_STATE.md` (19:56Z) switches the relevant V11 slot to `Sub25SealConcreteChildBFactory sub25SealOutCorSpec`, preserving the frozen invariant and avoiding the over-quantification problem. It assigns the dedicated `ChildBAnn_*` lane to the exterior annulus / endpoint turn and `S31S_*` to the localized sphere. These new Cdx25B modules are ready for their read-only use. This is a handoff at genuine remaining geometric hypotheses, not a closure of that V11 slot.

## Exact remaining blockers (not counted as closures)

1. **Localized dual sphere**: existence of `S31CSub25DualSpherePiece` / `S31CSub25DualSpherePieceV2` remains genuine. The input clearances are discharged by Cdx25B_03/09, but a full localized sphere, puncture and paired intersections must be constructed. The existing S32C_08A theorem is conditional on its three named pieces.
2. **Concrete meridian annulus**: construct one `Cdx25BAnnulusGeometry` on the actual shell exit + torus corridor + torus/base seam change + normal-frame turn. The strict retained-base middle segment, vertical arrival segment, and extended sphere cap are now proved in 19..28. Their full framing germs still need a compatible smooth turn (27 proves no naive pasting); the torus/base seam transition and the actual shell's full departure framing have not been matched. All intermediate core clearance from the exact dual obstacles, full-stage/body/collar avoidance, global annular injectivity, exact B attaching map and seam smoothing room must be verified simultaneously. The generalized strict-patch clearance in 20 requires the chosen closed obstacle to avoid the patch at normal radius ≤ 1; this has not been established for every exact-core obstacle along the whole chosen base strip. For the original sphere interface, also certify embedded outer half-collar and no cross-half core self-hit or otherwise work with the V2 arrival certificate. The exterior-corridor body and original pinched-shell spec do not become interchangeable merely from the common base segment.
3. **Joint selected body**: complete literal V3-compatible Body with ChildA and ChildB geometry, either through the concrete S31C specification or an exterior geometry not of that pinched-shell form. The frozen factory universally quantifies unrelated bodies, so only a fully inhabited projected obstruction would settle its falsity; the conditional barrier and local model obstruction do not. Do not report a decrement of the three geometric pieces merely from the joint assembly.
4. The 19:56Z SWARM_STATE read confirms Sub2.5 remains on the active critical path (concrete V11 slot, still open). No auto-chain because ChildB itself has not closed. Do not count these verified subgeometries as discharge of either full named S31C piece or the literal or concrete ChildB factories.

## Current continuation — Cdx25B_29..40 (2026-12-07, 20:34Z)

**The base-middle geometric segment is now constructed on both concrete body routes under the actual ClosedLoc handoff and a supplied V2 sphere.** This is a genuine regular 4D annulus, not an assumed annulus/interface and not a path of core circles. The former own-neck clearance gap in the strict base is resolved. The literal full ChildB and its concrete factories are still OPEN; the localized sphere and shell-side/turn/seam assembly are not claimed.

| Module | New verified geometric contribution |
|---|---|
| `29_RelativeGraphTransport4D` | A smooth moving-centre shear maps any sufficiently close smooth normal graph to another. It preserves the normal coordinate and fixes every point outside its bounded moving support. |
| `30_GraphTransportInRoom4D` | `cdx25B_relative_graph_transport` uses radial contraction of the normal parameter and finitely many shears, with one compact support strictly inside an arbitrary open planar room. It preserves holes and point obstacles even if linear interpolation in the base would cross them. |
| `31_RelativeSphereFiberChart4D` | Simultaneously straightens the old neck graph and matches the sphere fibre, with compact support away from the actual puncture seams. This handles differing old-probe and sphere straightening maps. |
| `32_StripAvoidOwnNeck4D` | Positive-width smooth strip avoiding every round puncture and the additional fixed neck point, with extension beyond both endpoints. |
| `33_RelativeBaseAnnulus4D` | `cdx25B_relative_lifted_base_annulus_of_strict_patch`: lifts this strip into an actual regular, injective 4D annulus. The own neck/slab is cleared by the fixed-point avoidance, while independent closed obstacles only require clearance on the strict patch (not the whole retained base). The explicit strip coordinates and a uniform positive radial band around the **whole strip rectangle**, not only the annulus image, are exported. The band has `1 < R-e_band` and `R+2*e_band < 1+e₀`, with pointwise simultaneous obstacle and sphere-interior clearance. |
| `34_ExactCoreClearBaseAnnulus4D` | Instantiates the middle segment at an actual Stage-1 puncture seam, arbitrarily close on its exterior retained-base side, and at the supplied sphere hit. The **whole** annulus avoids Stage-3 obstacles, every body carrier, every Stage-1 thickening, all Round-1 A cores and exact dual cores (including the own neck/slab), and the open sphere framing; it remains inside the chosen original control room at the native radius. |
| `35_StrictBaseExternalClear4D` | ClosedLoc clears the entire strict patch of all closed local-fill disks, all foreign collars and the own closed half-collar. Its remaining own inner half is contained in the retained base by the prepared overlap and saturated taper, so disjointness from Stage-1 thickening upgrades clearance to **all full outer collars**. |
| `36_FullExternalBaseAnnulus4D` | `cdx25B_exactCore_clear_base_annulus_closedLoc` proves the full returned annulus avoids every `v5cStage1ExtObstacle S1 l` (not only the target label), with exact endpoint cores, returned strip map and genuine endpoint germs. The entire strip-band certificate is also exported in the actual control room, including closed local-fill/collar pieces, the fixed obstacle union and all old necks. |
| `37_ArrivalGermRelativeChart4D` | `cdx25B_relative_arrival_germ_chart` transport is deliberately reversed: move the **old neck graph in sphere coordinates**, supported away from an entire neighborhood of the sphere hit. Consequently the resulting chart coincides with the actual sphere chart at **all points of a full open arrival neighborhood**, and coincides with the original base chart near the Stage-1 seam. This is stronger than core-only matching in 31. |
| `38_ConcreteBaseSegment4D` | Theorems `cdx25B_concrete_base_segment_s31c` and `cdx25B_concrete_base_segment_outCor` consume the actual target puncture of the chosen branch, directly using `Spec.U_mer`, `hUmer_stage1`, and the native control budget. Own/foreign probe data are extracted from the V3 handoff. |
| `39_ThinExactEndpointFrames4D` | Uniform positive normal thinning fits both entire framing disks inside the actual endpoint germs. Regularity, injectivity, image containment and all clearances survive exact reparametrization. |
| `40_ConcreteFramedBaseSegment4D` | `cdx25B_framed_concrete_base_segment_s31c` and `cdx25B_framed_concrete_base_segment_outCor` return the full explicit framed boundaries at the literal target seam-side point and sphere-side point, with positive widths in the original base and sphere charts. The annulus stays inside the original `U_mer`, has no control-radius loss, and satisfies all obstacle clearances listed above. |

The new wrappers use a **supplied** `S31CSub25PuncturedDualSphereV2`, and the additional `V0Stage1ClosedLocalFillClear S1` available on the V11 ClosedLoc route. No assertion is made that an arbitrary weak V3 handoff has ClosedLoc, or that arbitrary literal Body data has a B exit. The original frozen targets and interfaces are untouched. These are necessary geometric witnesses on the selected body, not a proof of a new universally quantified factory.

**Remaining exact blockers:** the unconditional localized paired sphere, a complete relative regular shell B exit and torus/base seam crossing into the now-constructed base segment, and the actual full framing turn with matched collars and smoothing room into the localized sphere cap. The independent ChildBAnn lane has authored a full Euclidean framing-turn model, but only its turn-primitives build is verified at this read-only check; its entire manifold annulus and gluing are not established here. S31S has compiled the graph straightening/push machinery through 00C3 but no unconditional `S31CSub25DualSpherePieceV2` has been located. None of these is silently assumed as established. The latest read-only 20:33Z SWARM_STATE records V13 (pillar B closed, 4/5 atomic, 22/24 secondary, 4 named F3 assumptions) with slot 4 OPEN. The designated attacker is now auditing the lack of any B-boundary collar/corridor data in Sub25SealOutCorBodyCert. In particular, the concrete wrappers here do not establish a full cap for that weak certificate; the literal and concrete ChildB factories remain unclosed. Thus the requested k:3→2 decrement and auto-chain are not triggered.

## Final local build and axiom audit (20:36Z)

All target builds used the prescribed concurrency queue. No bare `lake build` or `lake clean` was run. Only the exclusive Cdx25B Lean sources and this report were modified; the original target statements and frozen invariant were not edited.

```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D
```

**Exit 0; Build completed successfully (4220 jobs).** Each listed source has a saved trace with zero target warning/error records. Raw source token scan is clean; all source modules have fewer than 600 lines. The aggregate audit imports all lane modules and prints all 115 audited proof declarations. All 115 outputs are exactly `[propext, Classical.choice, Quot.sound]` after normalizing line wrapping. No independent Claude gate or target closure is asserted.

### Current source manifest

| Source file | SHA256 | Lines | Build / target warnings |
|---|---|---:|---|
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_01_PointwiseBranchResolution4D.lean` | `eada2dbb6a354aa4460ce26a90233987993359846c901b1b396875be1970a946` | 302 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_02_PointwiseRound1Assembly4D.lean` | `df7550cd15468d8c218b4586fd5407a3a3af4a4a69e730bf85e8a7fd61790ea2` | 537 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_03_BodyInterfaceClearances4D.lean` | `6e34d88c849489f5e9832cbc1a9750ac8164b60b125db73a3c0ce3d900aee4d5` | 150 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_04_JointV3Assembly4D.lean` | `926cb3ca6f5c308c75288c46dc29d42d1e0fbc9b3889f7c3d6384d7c3b9f9ff7` | 114 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_05_MeridianGapCircle4D.lean` | `29ab77160f72efe05703c7897c1893573bf85ac11ded87b1f8468f42385dde08` | 98 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_06_MeridianProjectionObstruction4D.lean` | `426f2ba03bd62a3b7e22ccf66708926e4f3b10b8f64ca03bc2e8302c63950118` | 156 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_07_MeridianCoreSlide4D.lean` | `44b4b07e35dd75f377d41b8448a0a96a16ff6f3398afef735b87604151901c31` | 163 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_08_ExteriorAnnulusAssembly4D.lean` | `738c9c7c47ffe0c2911d2b9a2dbd994f747eaaec61df52c143c6b7507bc64d86` | 274 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_09_JointExteriorCorridor4D.lean` | `39d56602c7af67e66de746ced3093dde588e3578d4d36560a3680b0fca70660f` | 113 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_10_LiftedMeridianSlide4D.lean` | `b66b600f87f1d290454ee257723b8b257591cbf5e9542308d26de420ad31e31a` | 83 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_11_ExactShellExitCore4D.lean` | `a1e0199cd1039b0130822106e81779cd23cc0e510442351a0684749ab78311a1` | 105 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_12_LiftedShellExit4D.lean` | `5580ee996ad0affaad8ef4352f88fa5cbebd03201f2989d4b7881a33cede265e` | 106 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_13_MeridianTubeV2Reduction4D.lean` | `68cd0c7ee82a03bb84c91b8c7224ec0d039a164875b0e093ab95c48d1f8fe5c3` | 138 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_14_RetainedBasePath4D.lean` | `b73154fe8d75da4d15708fa0aa36ee5e7b0a439b9b77a8e5cf5c67c62a8386cb` | 145 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_15_Stage1BasePath4D.lean` | `92c3331d129ab307085323f3d2c562cca201de258a830381629308b65f6c3031` | 66 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_16_StrictRetainedBasePath4D.lean` | `8aeb5b140376cc0c8ce5f1bfb2b2ff7b6cd2b072326366bf0de841b1232b5557` | 80 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_17_StraightenedBaseExterior4D.lean` | `45e3ebb5978cbe280dca2d2d454ad5b57a03e5671391f721b6e751dc295ef04e` | 118 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_18_StraightenedNormalCollar4D.lean` | `5bfb85006c11616a0174e59423ff20b7c1a8d2b9654d63e7b2c68fa2e70b5762` | 104 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_19_SmoothRetainedStrip4D.lean` | `d3ecc674459a41e17f5fa9f08c3e1808404f585d19c2e443c5f8c5440902817c` | 129 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_20_StrictBaseCollar4D.lean` | `8603d8afe828282dc6dce776c0ffd33b5669a4bfc0e0bf7c5ea41b3b8eb9de79` | 215 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_21_BaseAnnulusCoordinates4D.lean` | `4b4d49fe3f3cea6c05e90b1e3ee12a9a6151508d65a48b96f6a286e1fbc15780` | 155 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_22_LiftedBaseAnnulus4D.lean` | `3f297912068c4cd4abb23be7fd8a3431c6ba46efe2a559b45a27f808cf9d1afc` | 209 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_23_ArrivalCoordinates4D.lean` | `54eff35981fe84d472c10765d776f7884cb5d1cad53d47fc47dd626c0062fec7` | 136 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_24_ExactSphereArrival4D.lean` | `f79dabca6525bce3a7147cf22ce308bf1291c42ff32ec330790812997552da58` | 151 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_25_ExtendedSphereCap4D.lean` | `e1a85b3e9b834da1e29285ced878eb62843781d97a9c6e0d0935b7ec97b5c292` | 217 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_26_SeamToSphereBaseAnnulus4D.lean` | `4b5d81d464ab7bb54f011131aa734bc2cedd6f778f9194bcad8862dadf907187` | 138 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_27_EndpointFramingGap4D.lean` | `8ecd9ba7dd7ad9b580c627986d29992d854bec2024a73c677152a09e3c58e3bc` | 52 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_28_ControlledSphereArrivalCap4D.lean` | `5dfaf67c9e6fbc6107ad0c0a187da60b823d9a5c2e0ac0e493cdfe45a4f45517` | 92 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_29_RelativeGraphTransport4D.lean` | `dd3448fe6404720445ec2bad6d8c547b2af351d30f691162e70ade8ff794e329` | 127 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_30_GraphTransportInRoom4D.lean` | `5ba8c10231289ad8dd383cb1066b2944975a7415da9f1226753e2e754a501240` | 117 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_31_RelativeSphereFiberChart4D.lean` | `288c04288580f337f8db3cbf77089bc4191a81ee370826b74534f8c6cb28e468` | 213 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_32_StripAvoidOwnNeck4D.lean` | `00a3ddfef68509628a3d674b8d3380d68da7c3b35998c407a13f13c23dc6fce3` | 66 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_33_RelativeBaseAnnulus4D.lean` | `f518a3561cf5a569d1bec73111a587a0925cf6ebd571d6dcd25a65a095f60952` | 360 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_34_ExactCoreClearBaseAnnulus4D.lean` | `7b3311241f8f4fb79a3751fd8db968381b3984d2819459be045a492d47f50765` | 294 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_35_StrictBaseExternalClear4D.lean` | `6c3e7047eaceaaf6c4a1cdd5a04b5d4022f49027a179a6011e2f7684494ec5cb` | 167 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_36_FullExternalBaseAnnulus4D.lean` | `3a53c62f93d8f69bc4b052003024063ff17de2d7344e3aea2dece4ce32e9a99d` | 123 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_37_ArrivalGermRelativeChart4D.lean` | `3244f2fa49b160f1947df925ade360c6f8c4392f6ba1e386a4ec3a6535d0642f` | 178 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_38_ConcreteBaseSegment4D.lean` | `ed784bd6bbf76ca9f4c506ca9a1e4d90e0a5848c12011737c7369e20f8c51d7a` | 145 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_39_ThinExactEndpointFrames4D.lean` | `807418fb604ff02dce8f0596f1da5deba8abd366d6475da7ee31fc62e183bc96` | 202 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_40_ConcreteFramedBaseSegment4D.lean` | `ea84ac17a73306be01bbf0871ec3615c930675a071f08b0c0264f27ffe290079` | 117 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean` | `2ffb8af648d5674caf4b968b17a600b0a36a4fd79488e4670faa92a677514e22` | 168 | exit 0 / 0 |

**41 modules (40 proof modules + 1 audit), max 537 lines; 115/115 exact axiom outputs.**

### Verbatim aggregate `#print axioms` output

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:49:0: 'Poincare4DModern.Core.cdx25B_generic_small' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:50:0: 'Poincare4DModern.Core.cdx25B_body_small' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:51:0: 'Poincare4DModern.Core.cdx25B_childA_small' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:52:0: 'Poincare4DModern.Core.cdx25B_childB_small' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:53:0: 'Poincare4DModern.Core.cdx25B_round1_of_joint_data' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:54:0: 'Poincare4DModern.Core.cdx25B_parBdry_disj_retBase' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:55:0: 'Poincare4DModern.Core.cdx25B_body_clear_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:56:0: 'Poincare4DModern.Core.cdx25B_body_union_clear_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:57:0: 'Poincare4DModern.Core.cdx25B_body_union_clear_retBase' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:58:0: 'Poincare4DModern.Core.cdx25B_bB_subset_body' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:59:0: 'Poincare4DModern.Core.cdx25B_bB_clear_own_stage1' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:60:0: 'Poincare4DModern.Core.cdx25B_bB_clear_stage1' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:61:0: 'Poincare4DModern.Core.cdx25B_sub25V3_of_joint_factory' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:62:0: 'Poincare4DModern.Core.cdx25B_joint_factory_of_literal_pieces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:63:0: 'Poincare4DModern.Core.cdx25B_joint_factory_of_concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:64:0: 'Poincare4DModern.Core.cdx25B_sub25V3_of_concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:65:0: 'Poincare4DModern.Core.cdx25B_gap_circle_mem_exit' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:66:0: 'Poincare4DModern.Core.cdx25B_gap_circle_mem_path' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:67:0: 'Poincare4DModern.Core.cdx25B_exit_path_meet' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:68:0: 'Poincare4DModern.Core.cdx25B_disk_extension_hits_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:69:0: 'Poincare4DModern.Core.cdx25B_modelB_requires_leave_torus_dom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:70:0: 'Poincare4DModern.Core.cdx25B_childB_forces_exterior_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:71:0: 'Poincare4DModern.Core.cdx25B_no_childB_of_projection_barrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:72:0: 'Poincare4DModern.Core.cdx25B_meridianParameterPath_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:73:0: 'Poincare4DModern.Core.cdx25B_coreSlide_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:74:0: 'Poincare4DModern.Core.cdx25B_coreSlide_source' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:75:0: 'Poincare4DModern.Core.cdx25B_coreSlide_target' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:76:0: 'Poincare4DModern.Core.cdx25B_coreSlide_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:77:0: 'Poincare4DModern.Core.cdx25B_sphere_clear_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:78:0: 'Poincare4DModern.Core.cdx25B_singleChildB_of_annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:79:0: 'Poincare4DModern.Core.cdx25B_singleChildB_of_exteriorAnnulus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:80:0: 'Poincare4DModern.Core.cdx25B_childB_of_exteriorAnnuli' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:81:0: 'Poincare4DModern.Core.cdx25B_dualSphere_on_body' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:82:0: 'Poincare4DModern.Core.cdx25B_dualSphereV2_on_body' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:83:0: 'Poincare4DModern.Core.cdx25B_sub25V3_of_joint_exterior_annuli' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:84:0: 'Poincare4DModern.Core.cdx25B_lifted_coreSlide' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:85:0: 'Poincare4DModern.Core.cdx25B_exitDirection_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:86:0: 'Poincare4DModern.Core.cdx25B_exitCore_source' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:87:0: 'Poincare4DModern.Core.cdx25B_exitCore_target' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:88:0: 'Poincare4DModern.Core.cdx25B_exitCore_positive_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:89:0: 'Poincare4DModern.Core.cdx25B_exitDirection_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:90:0: 'Poincare4DModern.Core.cdx25B_exitCore_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:91:0: 'Poincare4DModern.Core.cdx25B_lifted_exit_core' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:92:0: 'Poincare4DModern.Core.cdx25B_meridianTubePieceV2_of_annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:93:0: 'Poincare4DModern.Core.cdx25B_sub25V3_of_concreteV2_annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:94:0: 'Poincare4DModern.Core.cdx25B_meridianTubePiece_of_annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:95:0: 'Poincare4DModern.Core.cdx25B_retainedPush_fix' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:96:0: 'Poincare4DModern.Core.cdx25B_retainedPush_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:97:0: 'Poincare4DModern.Core.cdx25B_retainedPush_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:98:0: 'Poincare4DModern.Core.cdx25B_exists_retainedBasePath' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:99:0: 'Poincare4DModern.Core.cdx25B_basePath_to_sphere_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:100:0: 'Poincare4DModern.Core.cdx25B_exists_strict_retainedBasePath' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:101:0: 'Poincare4DModern.Core.cdx25B_straightening_image_retained' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:102:0: 'Poincare4DModern.Core.cdx25B_straightened_normal_outside_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:103:0: 'Poincare4DModern.Core.cdx25B_straightened_normal_collar_clear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:104:0: 'Poincare4DModern.Core.cdx25B_branchResolution' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:106:0: 'Poincare4DModern.Core.cdx25B_exists_smooth_retainedStrip' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:107:0: 'Poincare4DModern.Core.cdx25B_straightening_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:108:0: 'Poincare4DModern.Core.cdx25B_strict_base_disj_own_torus' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:109:0: 'Poincare4DModern.Core.cdx25B_strict_patch_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:110:0: 'Poincare4DModern.Core.cdx25B_baseAnnulusDom_open' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:111:0: 'Poincare4DModern.Core.cdx25B_baseAnnulus_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:112:0: 'Poincare4DModern.Core.cdx25B_baseAnnulus_left_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:113:0: 'Poincare4DModern.Core.cdx25B_baseAnnulus_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:114:0: 'Poincare4DModern.Core.cdx25B_baseAnnulusInv_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:115:0: 'Poincare4DModern.Core.cdx25B_baseAnnulus_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:116:0: 'Poincare4DModern.Core.cdx25B_lifted_base_annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:117:0: 'Poincare4DModern.Core.cdx25B_arrivalDom_open' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:118:0: 'Poincare4DModern.Core.cdx25B_arrival_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:119:0: 'Poincare4DModern.Core.cdx25B_arrival_left_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:120:0: 'Poincare4DModern.Core.cdx25B_arrival_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:121:0: 'Poincare4DModern.Core.cdx25B_arrivalInv_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:122:0: 'Poincare4DModern.Core.cdx25B_arrival_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:123:0: 'Poincare4DModern.Core.cdx25B_arrival_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:124:0: 'Poincare4DModern.Core.cdx25B_exact_sphere_arrival' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:125:0: 'Poincare4DModern.Core.cdx25B_extended_sphere_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:126:0: 'Poincare4DModern.Core.cdx25B_base_annulus_near_seam_to_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:127:0: 'Poincare4DModern.Core.cdx25B_base_annulus_in_control_room' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:128:0: 'Poincare4DModern.Core.cdx25B_base_arrival_frames_need_turn' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:130:0: 'Poincare4DModern.Core.cdx25B_controlled_extended_sphere_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:132:0: 'Poincare4DModern.Core.cdx25B_graphTranslation_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:133:0: 'Poincare4DModern.Core.cdx25B_graphTranslation_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:134:0: 'Poincare4DModern.Core.cdx25B_small_relative_graph_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:135:0: 'Poincare4DModern.Core.cdx25B_relative_graph_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:136:0: 'Poincare4DModern.Core.cdx25B_normal_preserving_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:137:0: 'Poincare4DModern.Core.cdx25B_normal_preserving_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:138:0: 'Poincare4DModern.Core.cdx25B_fixed_compl_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:139:0: 'Poincare4DModern.Core.cdx25B_fixed_compl_preserves' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:140:0: 'Poincare4DModern.Core.cdx25B_strictBase_open' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:141:0: 'Poincare4DModern.Core.cdx25B_relative_sphere_fiber_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:142:0: 'Poincare4DModern.Core.cdx25B_exists_strip_avoid_point' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:143:0: 'Poincare4DModern.Core.cdx25B_relative_lifted_base_annulus_of_strict_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:144:0: 'Poincare4DModern.Core.cdx25B_relative_lifted_base_annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:145:0: 'Poincare4DModern.Core.cdx25B_baseAnnulusFixedObs_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:146:0: 'Poincare4DModern.Core.cdx25B_baseAnnulusFixedObs_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:147:0: 'Poincare4DModern.Core.cdx25B_exactCore_clear_base_annulus_of_strict_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:148:0: 'Poincare4DModern.Core.cdx25B_exactCore_clear_base_annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:149:0: 'Poincare4DModern.Core.cdx25B_allLocalAndCollar_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:150:0: 'Poincare4DModern.Core.cdx25B_strict_base_clear_localAndCollar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:151:0: 'Poincare4DModern.Core.cdx25B_straightened_strict_clear_localAndCollar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:152:0: 'Poincare4DModern.Core.cdx25B_ownCollar_sub_half_union_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:153:0: 'Poincare4DModern.Core.cdx25B_clear_all_collars_of_stage1' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:154:0: 'Poincare4DModern.Core.cdx25B_exactCore_clear_base_annulus_closedLoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:155:0: 'Poincare4DModern.Core.cdx25B_relative_arrival_germ_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:156:0: 'Poincare4DModern.Core.cdx25B_concrete_base_segment_in_room' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:157:0: 'Poincare4DModern.Core.cdx25B_concrete_base_segment_s31c' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:158:0: 'Poincare4DModern.Core.cdx25B_concrete_base_segment_outCor' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:159:0: 'Poincare4DModern.Core.cdx25B_annulusThin_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:160:0: 'Poincare4DModern.Core.cdx25B_annulusThin_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:161:0: 'Poincare4DModern.Core.cdx25B_baseAnnulus_exact_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:162:0: 'Poincare4DModern.Core.cdx25B_thin_regular_annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:163:0: 'Poincare4DModern.Core.cdx25B_thin_into_endpoint_germs' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:164:0: 'Poincare4DModern.Core.cdx25B_framed_concrete_base_segment' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:165:0: 'Poincare4DModern.Core.cdx25B_framed_concrete_base_segment_s31c' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:166:0: 'Poincare4DModern.Core.cdx25B_framed_concrete_base_segment_outCor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
