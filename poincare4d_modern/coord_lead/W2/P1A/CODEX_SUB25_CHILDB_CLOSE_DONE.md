# PARTIAL — CODEX_SUB25_CHILDB_CLOSE: exact framed retained-base segment and relative turn-ready chart on both concrete routes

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

## Current continuation — Cdx25B_29..43 (2026-12-07, 20:53Z)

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
| `41_SpherePunctureWidth4D` | `cdx25B_sphere_narrow_puncture`, `cdx25B_sphere_puncture_in_germ`: any supplied V2 punctured sphere admits arbitrarily small positive puncture framing width. The zero-offset subcap preserves its **entire** disc core map, not merely the core image. Hence its finite-double-point, transverse-hit and signed filled-pairing data persist, with unchanged sphere chart and radial scale. The narrowed full boundary disk can be placed in any open hit germ. |
| `42_TurnReadyBaseChart4D` | `cdx25B_relative_chart_regular`, `cdx25B_turn_ready_chart`: constructs one smooth regular injective relative chart on an open domain containing the complete certified strip band **and** narrowed sphere arrival cylinder. It agrees exactly with the actual sphere chart on the narrowed arrival disk and the original base chart in the seam-side germ. The band retains all closed external-obstacle clearances; the cylinder only has the original V2 arrival clearance. |
| `43_LiftBaseTurnModel4D` | `cdx25B_lift_base_turn_model`: given an actual smooth regular Euclidean turn model inside the certified band/cylinder, produces a regular globally injective manifold annulus, with the exact literal puncture attaching map, image in the native base room union the original corner ball, and clearance of spherical open framing, all body carriers, Stage-1 thickenings, Stage-3 obstacles and exact dual cores. This is a **conditional lift** of a genuine regular model, not model existence or a full shell-to-sphere annulus. |

The new wrappers use a **supplied** `S31CSub25PuncturedDualSphereV2`, and the additional `V0Stage1ClosedLocalFillClear S1` available on the V11 ClosedLoc route. No assertion is made that an arbitrary weak V3 handoff has ClosedLoc, or that arbitrary literal Body data has a B exit. The original frozen targets and interfaces are untouched. These are necessary geometric witnesses on the selected body, not a proof of a new universally quantified factory.

**Remaining exact blockers (latest read-only check 20:53Z):**

1. The unconditional localized paired sphere: `S31S_00D1_ObstaclePack4D` now has a compiled obstacle pack, including the planned full closed local-fill obstacles, but no unconditional `S31CSub25DualSpherePieceV2` has been located. The narrowing and lift here take an actual V2 sphere as data.
2. Complete relative regular shell B exit and torus/base seam crossing into the now-constructed base segment: the published certificate `Sub25SealOutCorBodyCert` records body containment and control rooms, not a compatible actual B-boundary exit/full framed corridor. The direct assembly must use a **common selected** body and not silently generalize a concrete construction to arbitrary Body. The conditional projection and remote-attachment obstructions above do not themselves refute an inhabited concrete factory.
3. Full framing turn and smoothing: `ChildBAnn_01A0_TurnPrimitives4D` and `ChildBAnn_01A1_TaylorAndSpeed4D` are compiled; the authored `01A2_BaseTurn3D` and `01A_BaseTurnModel4D` do not yet have saved successful builds at this check. `S31C_04B2A2_Stage1TorusTube4D` likewise has no saved successful build. The model lift in 43 is ready for a real certified model, but not its existence.
4. Exact obstacle and control-envelope distinction: the frozen V2 sphere's `hArr_disj_obs` clears `s2bLocalFillGropeUnion` (actual grope carriers), **not all closed local-fill disks**. `hFraming_disj_localFill` on the actual cap does not imply clearance on the full arrival cylinder. Module 42 certifies all closed disks on the strict-base band using ClosedLoc, while the arrival cylinder retains only the V2 clearance. Module 43 therefore does not claim full closed-local-fill-disk clearance on the union. This must come from stronger sphere arrival data or an independent direct proof when assembling the full external-obstacle package. Nor does separately bounded `U_mer` and corner-ball containment imply the native diameter bound on their union; an appropriate common control room must be supplied/proved.

The latest read-only `SWARM_STATE.md` (20:51Z, V13) records pillar B independently closed, 4/5 atomic items and 22/24 secondary items, with four named F3 assumptions. Slot 4 `Sub25SealConcreteChildBFactory sub25SealOutCorSpec` remains OPEN. The designated complementary lanes `Cdx25B2_*`, `S31S_*`, and `ChildBAnn_*` own the other active geometries. None has been modified or silently imported as an established but uncompiled theorem. Both the literal arbitrary-body factory and concrete full ChildB factory remain unclosed. Thus the requested k:3→2 decrement and auto-chain are not triggered.

## Final local build and axiom audit (20:53Z)

All target builds used the prescribed concurrency queue. No bare `lake build` or `lake clean` was run. Only the exclusive Cdx25B Lean sources and this report were modified; the original target statements and frozen invariant were not edited.

```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D
```

**Exit 0; Build completed successfully (4223 jobs).** Each listed source has a saved trace with zero target warning/error records. Raw source token scan is clean; all source modules have fewer than 600 lines. The aggregate audit imports all lane modules and prints all 123 audited proof declarations. All 123 outputs are exactly `[propext, Classical.choice, Quot.sound]` after normalizing line wrapping. No independent Claude gate or target closure is asserted.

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
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_33_RelativeBaseAnnulus4D.lean` | `ca0f364c852ceb79a2625d499f767cc29c73dc9b71b79ad7acfb2ee00d12033f` | 361 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_34_ExactCoreClearBaseAnnulus4D.lean` | `319e082646e5736b9af785cfa3d1c6f6b4e84eb33d7ab6ae13c3b83cdff21225` | 295 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_35_StrictBaseExternalClear4D.lean` | `6c3e7047eaceaaf6c4a1cdd5a04b5d4022f49027a179a6011e2f7684494ec5cb` | 167 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_36_FullExternalBaseAnnulus4D.lean` | `9fb39dce8801c83a29173ffde03d8588779da6d80cbd33bf611c915573df39dc` | 124 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_37_ArrivalGermRelativeChart4D.lean` | `3244f2fa49b160f1947df925ade360c6f8c4392f6ba1e386a4ec3a6535d0642f` | 178 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_38_ConcreteBaseSegment4D.lean` | `dda0adad0bdb0263c4f6b9c04375a43b6628fffac1841ab90c650cc7d59c52e9` | 146 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_39_ThinExactEndpointFrames4D.lean` | `807418fb604ff02dce8f0596f1da5deba8abd366d6475da7ee31fc62e183bc96` | 202 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_40_ConcreteFramedBaseSegment4D.lean` | `ea84ac17a73306be01bbf0871ec3615c930675a071f08b0c0264f27ffe290079` | 117 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_41_SpherePunctureWidth4D.lean` | `4a6296c78503771870ee46f5767f27d90d7b6d6cfcf5fe00cfab6772c401e90b` | 169 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_42_TurnReadyBaseChart4D.lean` | `a37bb65720ceb33f4c9b335de2219522d03bce8c95807695c1e9d424d3ef6167` | 223 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_43_LiftBaseTurnModel4D.lean` | `239b754ddbabc7ad129dd876d87ab726f25f88a6634d60a7a68df04a260b9bd4` | 126 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean` | `7ae233ece982e0ffb6255b1b3bb17f215508a1ea1785b63c08140fa22014bf3a` | 183 | exit 0 / 0 |

**44 modules (43 proof modules + 1 audit), max 537 lines; 123/123 exact axiom outputs.**

### Verbatim aggregate `#print axioms` output

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:54:0: 'Poincare4DModern.Core.cdx25B_generic_small' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:55:0: 'Poincare4DModern.Core.cdx25B_body_small' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:56:0: 'Poincare4DModern.Core.cdx25B_childA_small' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:57:0: 'Poincare4DModern.Core.cdx25B_childB_small' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:58:0: 'Poincare4DModern.Core.cdx25B_round1_of_joint_data' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:59:0: 'Poincare4DModern.Core.cdx25B_parBdry_disj_retBase' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:60:0: 'Poincare4DModern.Core.cdx25B_body_clear_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:61:0: 'Poincare4DModern.Core.cdx25B_body_union_clear_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:62:0: 'Poincare4DModern.Core.cdx25B_body_union_clear_retBase' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:63:0: 'Poincare4DModern.Core.cdx25B_bB_subset_body' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:64:0: 'Poincare4DModern.Core.cdx25B_bB_clear_own_stage1' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:65:0: 'Poincare4DModern.Core.cdx25B_bB_clear_stage1' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:66:0: 'Poincare4DModern.Core.cdx25B_sub25V3_of_joint_factory' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:67:0: 'Poincare4DModern.Core.cdx25B_joint_factory_of_literal_pieces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:68:0: 'Poincare4DModern.Core.cdx25B_joint_factory_of_concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:69:0: 'Poincare4DModern.Core.cdx25B_sub25V3_of_concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:70:0: 'Poincare4DModern.Core.cdx25B_gap_circle_mem_exit' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:71:0: 'Poincare4DModern.Core.cdx25B_gap_circle_mem_path' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:72:0: 'Poincare4DModern.Core.cdx25B_exit_path_meet' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:73:0: 'Poincare4DModern.Core.cdx25B_disk_extension_hits_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:74:0: 'Poincare4DModern.Core.cdx25B_modelB_requires_leave_torus_dom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:75:0: 'Poincare4DModern.Core.cdx25B_childB_forces_exterior_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:76:0: 'Poincare4DModern.Core.cdx25B_no_childB_of_projection_barrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:77:0: 'Poincare4DModern.Core.cdx25B_meridianParameterPath_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:78:0: 'Poincare4DModern.Core.cdx25B_coreSlide_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:79:0: 'Poincare4DModern.Core.cdx25B_coreSlide_source' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:80:0: 'Poincare4DModern.Core.cdx25B_coreSlide_target' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:81:0: 'Poincare4DModern.Core.cdx25B_coreSlide_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:82:0: 'Poincare4DModern.Core.cdx25B_sphere_clear_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:83:0: 'Poincare4DModern.Core.cdx25B_singleChildB_of_annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:84:0: 'Poincare4DModern.Core.cdx25B_singleChildB_of_exteriorAnnulus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:85:0: 'Poincare4DModern.Core.cdx25B_childB_of_exteriorAnnuli' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:86:0: 'Poincare4DModern.Core.cdx25B_dualSphere_on_body' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:87:0: 'Poincare4DModern.Core.cdx25B_dualSphereV2_on_body' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:88:0: 'Poincare4DModern.Core.cdx25B_sub25V3_of_joint_exterior_annuli' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:89:0: 'Poincare4DModern.Core.cdx25B_lifted_coreSlide' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:90:0: 'Poincare4DModern.Core.cdx25B_exitDirection_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:91:0: 'Poincare4DModern.Core.cdx25B_exitCore_source' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:92:0: 'Poincare4DModern.Core.cdx25B_exitCore_target' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:93:0: 'Poincare4DModern.Core.cdx25B_exitCore_positive_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:94:0: 'Poincare4DModern.Core.cdx25B_exitDirection_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:95:0: 'Poincare4DModern.Core.cdx25B_exitCore_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:96:0: 'Poincare4DModern.Core.cdx25B_lifted_exit_core' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:97:0: 'Poincare4DModern.Core.cdx25B_meridianTubePieceV2_of_annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:98:0: 'Poincare4DModern.Core.cdx25B_sub25V3_of_concreteV2_annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:99:0: 'Poincare4DModern.Core.cdx25B_meridianTubePiece_of_annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:100:0: 'Poincare4DModern.Core.cdx25B_retainedPush_fix' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:101:0: 'Poincare4DModern.Core.cdx25B_retainedPush_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:102:0: 'Poincare4DModern.Core.cdx25B_retainedPush_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:103:0: 'Poincare4DModern.Core.cdx25B_exists_retainedBasePath' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:104:0: 'Poincare4DModern.Core.cdx25B_basePath_to_sphere_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:105:0: 'Poincare4DModern.Core.cdx25B_exists_strict_retainedBasePath' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:106:0: 'Poincare4DModern.Core.cdx25B_straightening_image_retained' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:107:0: 'Poincare4DModern.Core.cdx25B_straightened_normal_outside_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:108:0: 'Poincare4DModern.Core.cdx25B_straightened_normal_collar_clear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:109:0: 'Poincare4DModern.Core.cdx25B_branchResolution' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:111:0: 'Poincare4DModern.Core.cdx25B_exists_smooth_retainedStrip' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:112:0: 'Poincare4DModern.Core.cdx25B_straightening_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:113:0: 'Poincare4DModern.Core.cdx25B_strict_base_disj_own_torus' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:114:0: 'Poincare4DModern.Core.cdx25B_strict_patch_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:115:0: 'Poincare4DModern.Core.cdx25B_baseAnnulusDom_open' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:116:0: 'Poincare4DModern.Core.cdx25B_baseAnnulus_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:117:0: 'Poincare4DModern.Core.cdx25B_baseAnnulus_left_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:118:0: 'Poincare4DModern.Core.cdx25B_baseAnnulus_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:119:0: 'Poincare4DModern.Core.cdx25B_baseAnnulusInv_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:120:0: 'Poincare4DModern.Core.cdx25B_baseAnnulus_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:121:0: 'Poincare4DModern.Core.cdx25B_lifted_base_annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:122:0: 'Poincare4DModern.Core.cdx25B_arrivalDom_open' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:123:0: 'Poincare4DModern.Core.cdx25B_arrival_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:124:0: 'Poincare4DModern.Core.cdx25B_arrival_left_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:125:0: 'Poincare4DModern.Core.cdx25B_arrival_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:126:0: 'Poincare4DModern.Core.cdx25B_arrivalInv_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:127:0: 'Poincare4DModern.Core.cdx25B_arrival_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:128:0: 'Poincare4DModern.Core.cdx25B_arrival_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:129:0: 'Poincare4DModern.Core.cdx25B_exact_sphere_arrival' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:130:0: 'Poincare4DModern.Core.cdx25B_extended_sphere_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:131:0: 'Poincare4DModern.Core.cdx25B_base_annulus_near_seam_to_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:132:0: 'Poincare4DModern.Core.cdx25B_base_annulus_in_control_room' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:133:0: 'Poincare4DModern.Core.cdx25B_base_arrival_frames_need_turn' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:135:0: 'Poincare4DModern.Core.cdx25B_controlled_extended_sphere_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:137:0: 'Poincare4DModern.Core.cdx25B_graphTranslation_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:138:0: 'Poincare4DModern.Core.cdx25B_graphTranslation_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:139:0: 'Poincare4DModern.Core.cdx25B_small_relative_graph_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:140:0: 'Poincare4DModern.Core.cdx25B_relative_graph_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:141:0: 'Poincare4DModern.Core.cdx25B_normal_preserving_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:142:0: 'Poincare4DModern.Core.cdx25B_normal_preserving_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:143:0: 'Poincare4DModern.Core.cdx25B_fixed_compl_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:144:0: 'Poincare4DModern.Core.cdx25B_fixed_compl_preserves' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:145:0: 'Poincare4DModern.Core.cdx25B_strictBase_open' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:146:0: 'Poincare4DModern.Core.cdx25B_relative_sphere_fiber_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:147:0: 'Poincare4DModern.Core.cdx25B_exists_strip_avoid_point' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:148:0: 'Poincare4DModern.Core.cdx25B_relative_lifted_base_annulus_of_strict_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:149:0: 'Poincare4DModern.Core.cdx25B_relative_lifted_base_annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:150:0: 'Poincare4DModern.Core.cdx25B_baseAnnulusFixedObs_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:151:0: 'Poincare4DModern.Core.cdx25B_baseAnnulusFixedObs_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:152:0: 'Poincare4DModern.Core.cdx25B_exactCore_clear_base_annulus_of_strict_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:153:0: 'Poincare4DModern.Core.cdx25B_exactCore_clear_base_annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:154:0: 'Poincare4DModern.Core.cdx25B_allLocalAndCollar_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:155:0: 'Poincare4DModern.Core.cdx25B_strict_base_clear_localAndCollar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:156:0: 'Poincare4DModern.Core.cdx25B_straightened_strict_clear_localAndCollar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:157:0: 'Poincare4DModern.Core.cdx25B_ownCollar_sub_half_union_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:158:0: 'Poincare4DModern.Core.cdx25B_clear_all_collars_of_stage1' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:159:0: 'Poincare4DModern.Core.cdx25B_exactCore_clear_base_annulus_closedLoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:160:0: 'Poincare4DModern.Core.cdx25B_relative_arrival_germ_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:161:0: 'Poincare4DModern.Core.cdx25B_concrete_base_segment_in_room' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:162:0: 'Poincare4DModern.Core.cdx25B_concrete_base_segment_s31c' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:163:0: 'Poincare4DModern.Core.cdx25B_concrete_base_segment_outCor' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:164:0: 'Poincare4DModern.Core.cdx25B_annulusThin_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:165:0: 'Poincare4DModern.Core.cdx25B_annulusThin_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:166:0: 'Poincare4DModern.Core.cdx25B_baseAnnulus_exact_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:167:0: 'Poincare4DModern.Core.cdx25B_thin_regular_annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:168:0: 'Poincare4DModern.Core.cdx25B_thin_into_endpoint_germs' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:169:0: 'Poincare4DModern.Core.cdx25B_framed_concrete_base_segment' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:170:0: 'Poincare4DModern.Core.cdx25B_framed_concrete_base_segment_s31c' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:171:0: 'Poincare4DModern.Core.cdx25B_framed_concrete_base_segment_outCor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:173:0: 'Poincare4DModern.Core.cdx25B_zeroOffset_subCap_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:174:0: 'Poincare4DModern.Core.cdx25B_zeroOffset_subCap_coreMap' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:175:0: 'Poincare4DModern.Core.cdx25B_zeroOffset_subCap_core' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:176:0: 'Poincare4DModern.Core.cdx25B_sphere_narrow_puncture' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:177:0: 'Poincare4DModern.Core.cdx25B_sphere_puncture_in_germ' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:179:0: 'Poincare4DModern.Core.cdx25B_relative_chart_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:180:0: 'Poincare4DModern.Core.cdx25B_turn_ready_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_Audit4D.lean:181:0: 'Poincare4DModern.Core.cdx25B_lift_base_turn_model' depends on axioms: [propext, Classical.choice, Quot.sound]
```


## Msg 27 / Msg 28 direct wide-body continuation — 2026-12-07 21:15Z

**Status: OPEN, with exact V14 Slot 4 adapter compiled.** This pass constructed the native middle annulus and the actual full framed shell exit on `CdxUltra25WideBodyData` itself, independently of the old literal-body conversion and ClosedLoc puncture-ball guard. It also proved the complete smooth cap assembly on a selected wide body from a certified incoming corridor, with sufficient control radius, exact attaching maps, all carrier clearance, finite double points, and transported original signed filled pairings. The remaining actual localized sphere and full incoming shell-to-base corridor are not constructed in this pass; no closure or k decrement is claimed.

### New verified results (Cdx25B_44–55)

| Module | Exact contribution |
|---|---|
| `44_CarrierBaseAnnulus4D` | Generalizes 34 to a closed carrier set disjoint from the retained base, without manufacturing an `Extra05ESub25BodyData` witness. The full regular annulus and certified strip band (including old own-label neck/slab avoidance) are constructed from these facts and the supplied actual V2 sphere. |
| `45_WideCarrierPatch4D` | Proves the actual wide body's entire carrier misses every retained base, including the original parent boundary. The actual local-fill **grope carriers** miss every retained base using only Stage-1 kind data; the strict patch clears the necessary closed half-collar and all foreign collars. This is the direct-wide carrier-only route, not the old full closed local-fill disk restriction. |
| `46_WideBaseSegment4D` | Constructs the base middle segment on the actual partner puncture of every indexed wide branch, chooses its genuine native control room, and exports the positive full strip band and endpoint germs using the actual V3 handoff. No ClosedLoc hypothesis and no supplied `U_mer` needed for `cdx25B_wide_base_segment`. |
| `47_CarrierTurnReady4D` / `48_CarrierTurnLift4D` | A narrowed V2 sphere, unchanged entire core and core map, exact arrival/source germs, and regular relative chart on the full strip band and arrival cylinder. Given the compatible turn model, its manifold lift now clears all actual local-fill carriers and **all full collars** as well as all body/Stage-1/Stage-3/exact dual core obstacles. The model's existence and the whole shell-side seam crossing remain separate. |
| `49_WideRegularExit4D` | `cdx25B_wide_regular_exit`: rescale the compact continuous wide collar of 46D to the 39 regular annulus. The original exact `bB` solid-torus attaching map and positive-time full inner framing are matched. The open annulus avoids the full `cdxUltra25_directChildCarrierObs B x`; the entire annulus avoids Stage-3 Whitney obstacle and all exact dual cores. Native diameter is preserved. This is a real geometric local exit, with no extra exit hypothesis. |
| `50_WideDirectChildAssembly4D` | `cdx25B_wide_coreEntry_of_annulus`: a precise direct cap construction for the **same B**. Uses the actual V2 sphere and regular full annulus, the existing smooth seam attachment, and signed pairing transport. It returns `CdxUltra25WideCoreEntryCap B x ((B.branch x).bB j)` exactly, with all the direct carrier fields. Proves an adequate top-cap scale budget allowing the annulus room at 1/8 of the cap radius. |
| `51_DirectMeridianBudget4D` | Adjacent native rooms need NOT lie in one native room: two meeting native segments fit at 1/16 of the cap radius; joining such an incoming piece to the native exit fits at 1/8. Provides a real controlled open smoothing room around the compact union. |
| `52_SphereClearExit4D` | Proves exact radial exit shortening preserves closed and open image inclusion. Once an actual V2 sphere is supplied, the actual wide exit can be shortened to avoid its **whole framing**, retaining all previously proved native budget and clearances. |
| `53_WideIncomingJoin4D` | `cdx25B_wide_exit_ready_exists` proves a positive certified exit exists on each actual supplied sphere; `cdx25B_wide_join_incoming_at` constructs one full regular annulus on the exact literal B attaching map from an incoming annulus matched to that very exit. Both smoothing rooms are chosen, not assumed, at the correct control radius. The first smoothing room avoids the entire sphere framing, all carrier obstacles and exact cores. `cdx25B_wide_coreEntry_of_incoming` then constructs the literal direct cap. The exit and incoming data are on one selected d, not a claim for every possible d. |
| `54_V14SelectedChildB4D` | `cdx25B_v14_childB_of_selected_incoming` has exact conclusion `V0D03SelectedCaseAChildBOnWideBody`, given `Cdx25BSelectedWideIncomingProvider`. The latter asks for a **jointly chosen** actual V2 sphere, positive certified d, and the compatible incoming corridor on the selected D.B. No arbitrary-sphere or arbitrary-d provider is demanded. This is a verified geometric reduction, not inhabitance of the provider. |
| `55_WideSphereAndTurnInputs4D` | `cdx25B_wide_dualSphereV2_on_body` discharges every nongeometric input to the V2 localized-sphere piece on the actual wide body. `cdx25B_wide_simultaneous_endpoint_data` returns the narrowed sphere, turn-ready chart, native base room and certified positive exit **simultaneously on that very narrowed sphere**. It takes the genuine V2 sphere as input. |

### Interface and remaining geometry — latest lead sync

Read-only `CLAUDE_LEAD_MSG_28.md` (20:55Z) and `Frontier_Swarm_V14.lean` now retire the V13 `Sub25SealConcrete{Body,ChildA,ChildB}Factory sub25SealOutCorSpec` trap. The new exact Slot 4 is `V0D03SelectedCaseAChildBOnWideBody`, with selected `D : CdxUltra25SelectedWideBodyData Sel` and `R2BSub25ChildAShellSpecV2 D.Body`. Module 54 is wired to that literal proposition without modifying it. The V14 source is present; its separate root-gate status is for the lead to confirm. `Sub25SealOutCorBodyCert` itself gives only native Stage-1 rooms and bA containment; no bB-in-room, framed exterior exit-to-base continuation, proximity to the dual sphere, or agreement outside the Stage-1 seam. Prior conditional obstruction results remain valid; this is not a proved counterexample to the existential selected-body route. No new audit of the retired arbitrary-body factory was performed.

**Exact genuine blockers (do not count as closed):**

1. The supplied `S31CSub25PuncturedDualSphereV2` still needs an unconditional localized paired-sphere construction: no unconditional proof of `S31CSub25DualSpherePieceV2` has been found in the compiled complementary lane at this check. `S31S_00D2A` and `S31S_00E1A` are compiled; the longer `00D2B` raw localized sphere has not yet yielded a saved successful build. Our 55 consumes its future genuine V2 output, not an apparent sphere premise.
2. `Cdx25BWideIncomingCorridor`: still construct one full regular manifold annulus joining the actual puncture solid torus of the selected sphere to the actual positive-time wide shell exit. Must prove global injectivity, complete simultaneous carrier and exact-core clearance, sphere-interior disjointness, and disjointness of its open part from the exit annulus. In particular, the wide bumped shell's exit is not the old pinched-shell five-leg model. At the Stage-1 torus/base seam, `hseam_glue` agrees only on the **closed** normal disk (norm ≤ 1); replacing it by equality above norm 1 is unjustified. The available R2B Taylor bridge is a continuous core homotopy, not a full regular framed annulus. The middle base strip and local departure are fully constructed; the sphere turn model and the full shell-to-base transition must actually be joined to them. Separate native size bounds no longer block the direct assembly, by module 51.
3. The new provider is on the actual selected wide body but is still a premise. No proof of literal `Extra05ESub25_ChildBCapFactory`, original `S31CSub25MeridianTubePiece(V2)`, `Sub25SealConcreteChildBFactory sub25SealOutCorSpec`, or unconditional V14 Slot 4 is asserted. The user-requested k reduction and auto-chain are not triggered. The independent ChildA and Sub2.4 lanes remain read-only.

### Build / audit evidence

Only the authorized `Cdx25B_*` files and this report were written; `Inv2 = V0CanonicalInv2V3`, Pillar B, literal target definitions, and other-lane sources are unchanged. All builds were invoked through the prescribed shared concurrency queue. Intermediate failed attempts were repaired, and two duplicate in-flight builds of our own 52 were stopped before a single successful rebuild. The final aggregate build:

```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D
```

**Exit 0; Build completed successfully (4463 jobs).** All 13 new modules have zero target diagnostic warnings/errors in their saved traces. Raw banned-token scan is clean for every Cdx25B source; all 57 lane modules remain under 600 lines (maximum 537). The preceding 123 proof declarations and the 36 new proof declarations have exact three-standard-axiom outputs. The new aggregate audit imports the previous audit without modifying it.

| Source | SHA256 | Lines | Build / target warnings |
|---|---|---:|---|
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_44_CarrierBaseAnnulus4D.lean` | `a71d3807af3be69f8f1a3162eb3367a371e3ca332e9d27d3bf365fd91abfa49c` | 252 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_45_WideCarrierPatch4D.lean` | `ea8f1c44f1e428c9c7048149281bbad24598b350e7fdffce3c815a65f8cc924e` | 141 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_46_WideBaseSegment4D.lean` | `da0e27f8c876420be3438489b999f823f90ea176f3fbd0e4f8d62ccd0f7a9923` | 164 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_47_CarrierTurnReady4D.lean` | `f7eab2f8704b02872ce4e504802267255c267833d85b759f988029a84dcfc2a8` | 138 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_48_CarrierTurnLift4D.lean` | `22fbecdeba614a4ea50f303689911bb9ec899d70a9894ff73c37a262bd6df28e` | 142 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_49_WideRegularExit4D.lean` | `c5ebcc4e665f6dfb20f01307896dc1e1391362a5298e82d49043f27e0667becf` | 137 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_50_WideDirectChildAssembly4D.lean` | `79e650d63d8a29393f288860e195f74dcd3fc983e1c1c0a6d7a3200f8a6d7277` | 207 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_51_DirectMeridianBudget4D.lean` | `a9e7f7291c50f39e5f260d807d7237b5652917cb39dec11061cf1b806e9debf2` | 102 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_52_SphereClearExit4D.lean` | `33df218a41f601410ea460af4c4d89649870ba9b0933e8d88daad02d7509848d` | 165 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_53_WideIncomingJoin4D.lean` | `3bbcf1bc7e0d5d0d82d6c3b78b64f34aa4ad4f55f0ac28cfe134806c78f0c86a` | 214 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_54_V14SelectedChildB4D.lean` | `0a3c5472a152ab428d8b49d87215d65e132149f93c592b2fd3581b2cbea9a455` | 55 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_55_WideSphereAndTurnInputs4D.lean` | `bda28a1e6e490e8b4748b1670aa3bdcf490107021d6be858860332cbee5cb4b4` | 112 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean` | `34881f457c0a195d8c532dcd16a4061b37c7b5dfeb75535cc3ef1446d91fdc81` | 42 | exit 0 / 0 |

### Verbatim new aggregate `#print axioms` output

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:6:0: 'Poincare4DModern.Core.cdx25B_carrierFixedObs_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:7:0: 'Poincare4DModern.Core.cdx25B_carrierFixedObs_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:8:0: 'Poincare4DModern.Core.cdx25B_carrier_base_annulus_of_strict_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:9:0: 'Poincare4DModern.Core.cdx25B_wide_body_clear_retained' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:10:0: 'Poincare4DModern.Core.cdx25B_carrierLocalAndCollar_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:11:0: 'Poincare4DModern.Core.cdx25B_retained_clear_local_carriers' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:12:0: 'Poincare4DModern.Core.cdx25B_strict_carrier_patch_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:13:0: 'Poincare4DModern.Core.cdx25B_straight_carrier_patch_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:14:0: 'Poincare4DModern.Core.cdx25B_wide_base_segment_in_room' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:15:0: 'Poincare4DModern.Core.cdx25B_wide_base_segment' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:16:0: 'Poincare4DModern.Core.cdx25B_carrier_turn_ready_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:17:0: 'Poincare4DModern.Core.cdx25B_lift_carrier_turn_model' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:18:0: 'Poincare4DModern.Core.cdx25B_exit_annulus_param' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:19:0: 'Poincare4DModern.Core.cdx25B_wide_regular_exit' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:20:0: 'Poincare4DModern.Core.cdx25B_directMerRadius_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:21:0: 'Poincare4DModern.Core.cdx25B_wide_seam_in_body' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:22:0: 'Poincare4DModern.Core.cdx25B_wide_sphere_clear_carriers' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:23:0: 'Poincare4DModern.Core.cdx25B_direct_cap_size' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:24:0: 'Poincare4DModern.Core.cdx25B_wide_coreEntry_of_annulus' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:25:0: 'Poincare4DModern.Core.cdx25B_directIncomingRadius_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:26:0: 'Poincare4DModern.Core.cdx25B_native_cap_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:27:0: 'Poincare4DModern.Core.cdx25B_two_native_segments_small' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:28:0: 'Poincare4DModern.Core.cdx25B_incoming_and_exit_small' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:29:0: 'Poincare4DModern.Core.cdx25B_annulus_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:30:0: 'Poincare4DModern.Core.cdx25B_regular_annulus_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:31:0: 'Poincare4DModern.Core.cdx25B_joined_meridian_room' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:32:0: 'Poincare4DModern.Core.cdx25B_exit_annulus_of_param' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:33:0: 'Poincare4DModern.Core.cdx25B_exit_image_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:34:0: 'Poincare4DModern.Core.cdx25B_wide_exit_clear_sphere' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:35:0: 'Poincare4DModern.Core.cdx25B_wide_exit_ready_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:36:0: 'Poincare4DModern.Core.cdx25B_wide_join_incoming_at' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:37:0: 'Poincare4DModern.Core.cdx25B_wide_coreEntry_of_incoming' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:38:0: 'Poincare4DModern.Core.cdx25B_v14_childB_of_selected_incoming' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:39:0: 'Poincare4DModern.Core.cdx25B_wide_dualSphereV2_on_body' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:40:0: 'Poincare4DModern.Core.cdx25B_wide_turn_ready' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_ContinuationAudit4D.lean:41:0: 'Poincare4DModern.Core.cdx25B_wide_simultaneous_endpoint_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


## Live lead sync at 21:22Z — actual turn model compiled; V15 replaces V14

The new `SWARM_STATE.md` (21:21Z) confirms V14 root walk PASS but formally records **Obstruction 20**: `R2BSub25ChildAShellSpecV2` is impossible on positive-genus bodies (`Cdx25P1_33`, `CdxAstra25_VerticalSlab4D`). Therefore the V14-specific adapter in module 54 is historical only and is **not** a nonvacuous geometric closure. The direct wide-body construction in 44–53 and 55 never uses that impossible spec. The new active frontier source is V15, with `V0D04SelectedCaseAChildBOnWideBodyV3` and existential `V0D04JointCaseAR2BV3AndChildB`. The V15 source bridge has a compiled trace; independent root acceptance remains the lead's responsibility.

**The actual base-side sphere turn is now constructed** (not just a lift conditional on turn-model existence):
- `56_WideTaperReady4D`: `cdx25B_wide_exit_taper_ready` chooses one radial taper on the actual target torus. Its thresholds `lo = 1+μ/4`, `hi = 1+μ/2` use the plan's positive `μ = ε_min_tor t`. Further shortening the already sphere-clear exit preserves its full carrier/dual-core clearance and size, and ensures the taper equals the full wide twist on the **entire framed exit**, as well as every raw shell targeting that torus. Below lo it is exactly the identity, so the low-radius Stage-1 seam can remain unmodified. This does not assume the old pinched-shell corridor is already built or that its transported image clears the actual bodies.
- `57_ActualCarrierBaseTurn4D`: `cdx25B_carrier_base_turn_exists` imports the now-compiled `ChildBAnn_01A_BaseTurnModel4D` and actually instantiates its explicit regular injective Euclidean framing bridge in the carrier-only chart of 47/48. The full sphere-side attaching map is exact (identity reflection flag). The full horizontal outer frame is explicitly returned in the relative chart, with the exact linear radial tail and positive width. The lift avoids all body carriers, Stage-1 thickenings, Stage-3 obstacles, exact dual cores, actual local-fill grope carriers, all full outer collars and sphere open framing. Its image lies in the native base room union the native corner ball, and those two rooms meet at model radius 9/8. Thus the former sphere-side turn-model existence gap is removed, given the genuine V2 sphere. It is still not an actual annulus to the wide shell.

Remaining: the localized paired sphere on the actual body, the actual regular shell-to-base seam crossing (including full frame matching at the now-computed base-side exit, positive-time clear corridor and global injectivity), and proof of the pointwise combined incoming certificate. No reliance on the obsolete V14 spec is needed for these. The newer `ChildBAnn_01B` exit-turn model is not yet compiled at this check; do not conflate its intended endpoint with the actual finished torus/base bridge.

| Source | SHA256 | Lines | Build / target warnings |
|---|---|---:|---|
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_56_WideTaperReady4D.lean` | `5ea4446e3726c012e0973e7dba066fde8ca3fde6475f24c5769809530cd119eb` | 145 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_57_ActualCarrierBaseTurn4D.lean` | `ae416e56a51454b6350d888dc9a6e581d31b84fc27ec05ef1d4a9346d5f4ec9d` | 119 | exit 0 / 0 |

Verbatim saved build axiom outputs:

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_56_WideTaperReady4D.lean:142:0: 'Poincare4DModern.Core.cdx25B_pinch_preserves_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_56_WideTaperReady4D.lean:143:0: 'Poincare4DModern.Core.cdx25B_old_framed_exit_radial_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_56_WideTaperReady4D.lean:144:0: 'Poincare4DModern.Core.cdx25B_wide_exit_taper_ready' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_57_ActualCarrierBaseTurn4D.lean:118:0: 'Poincare4DModern.Core.cdx25B_carrier_base_turn_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### V15 direct ChildB witness chain — compiled (21:24Z)

cdx25B_v15_childB_of_selected_incoming has literal conclusion V0D04SelectedCaseAChildBOnWideBodyV3 on the new SpecV3 inputs. cdx25B_v15_joint_of_selected_incoming has literal conclusion V0D04JointCaseAR2BV3AndChildB: one existentially chosen generic family, puncture selection and D, with its same SpecV3 and pointwise selected sphere, exit and incoming corridor. The joint theorem does **not** use the refuted SpecV2 or quantify over other chosen bodies, and the direct cap theorem remains independent of either ChildA spec. These are conditional geometry reductions; neither new provider is proved inhabited.

| Source | SHA256 | Lines | Build / target warnings |
|---|---:|---:|---|
| BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_58_V15SelectedChildB4D.lean | 8c1d068338885ac4c1315079a0b9b073d78129f22fbf4da175ca5a863bd8fc03 | 102 | exit 0 / 0 |

Build completed successfully (4516 jobs). Verbatim outputs:

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_58_V15SelectedChildB4D.lean:100:0: 'Poincare4DModern.Core.cdx25B_v15_childB_of_selected_incoming' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_58_V15SelectedChildB4D.lean:101:0: 'Poincare4DModern.Core.cdx25B_v15_joint_of_selected_incoming' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Final V15 audit (21:25Z)

Aggregate target Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_V15Audit4D built via lean_slot_exec.sh, exit 0 (4525 jobs). It imports the 123-proof original audit and the 36-proof continuation audit, and prints the final 6 proofs. Across all **61 lane modules**, saved target traces are clean (0 warnings, 0 errors); all sources pass the raw banned-token scan and the 600-line bound (max 537). Total distinct audited proof declarations: **165**, all exactly the three standard Lean axioms.

| Source | SHA256 | Lines | Build / target warnings |
|---|---:|---:|---|
| BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_V15Audit4D.lean | 1f1e6c1b708b90354dcf1c075f69f8f35759fe01a76f6ce0568d73803f8911e2 | 12 | exit 0 / 0 |

Verbatim final aggregate output:

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_V15Audit4D.lean:6:0: 'Poincare4DModern.Core.cdx25B_pinch_preserves_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_V15Audit4D.lean:7:0: 'Poincare4DModern.Core.cdx25B_old_framed_exit_radial_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_V15Audit4D.lean:8:0: 'Poincare4DModern.Core.cdx25B_wide_exit_taper_ready' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_V15Audit4D.lean:9:0: 'Poincare4DModern.Core.cdx25B_carrier_base_turn_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_V15Audit4D.lean:10:0: 'Poincare4DModern.Core.cdx25B_v15_childB_of_selected_incoming' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_V15Audit4D.lean:11:0: 'Poincare4DModern.Core.cdx25B_v15_joint_of_selected_incoming' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Final status: **OPEN**. V15 geometry adapter ready, but the actual localized sphere and actual regular shell-to-base/seam corridor remain to be supplied; no reduction in named open hypotheses is claimed. The open target is not counted closed by the obsolete V14 SpecV2 implication.


## GPT review directive / Msg 29 — 2026-12-07 21:45Z — positive-puncture same-body continuation

**Receipt: GPT29-SAMEBODY. Status: OPEN; no k decrement.** The active root remains V15 and the target is the same selected body with both direct caps, not the old universally quantified factory. No changes to the lead's SWARM_STATE, GPTLead29 files, frozen Inv2, target definitions, or any other lane. This is a genuine new local geometric construction and entry-level witness, **not** a declaration of the complete positive-genus double-cap instance. No third-slot adapter was added.

### Exact new evidence, with puncture provenance

- **`Poincare4DModern.Core.cdx25B_positive_wide_both_entries` (63)**: Given legal Stage-1 clearance, a separated family and Case-A selection, and a specified actual original `p : S2BPuncIdx Sel`, constructs **one** wide body `B` through `cdxAstra25_exists_wideBody_with_clear_straight_tails` and realizes exactly `j := (B.branch p.1).puncEquiv.symm p.2`. The output proves `(B.branch p.1).puncEquiv j = p.2` and `0 < (B.branch p.1).g`. On that very B,j it supplies a genuine R2B ChildA longitudinal entry bundle with its full bA boundary parameter equality, a positive outer tail disjoint from **every** body environment, and a regular full 4D ChildB departure with its exact bB boundary, open-carrier avoidance, entire-annulus Stage-3 / exact-dual avoidance, and native diameter. No replacement of G, Sel, B, or j after the entry is chosen. This establishes entry-level coexistence, not the full inner ChildA taper or the full ChildB cap.
- **`Poincare4DModern.Core.cdx25B_reserved_positive_regular_exit` (65)**: Gives a second, distinct concrete witness on **one literal selected D** with a closed interior ChildA corridor reserved before construction (via the independently compiled `Cdx25P1_43`). It preserves the transported original puncture, the complete reservation disjointness, `Sub25SealOutCorBodyCert D.Body`, and positive actual wide genus, and constructs a *regular* ChildB annular departure on `D.B` at `D.f p.1 i`; both boundary maps are specified, including the literal `(D.Body.branch p.1).bB i` via its exact metadata equality. This is stronger than a continuous collar or a core-only exit. The two witness theorems are NOT asserted to choose the same B as one another; each is internally same-body.
- Both theorems take an actual **given** original puncture. This is not a proof that an arbitrary legal upstream input necessarily has a puncture, nor fabrication of a concrete underlying topological input. For an actual mixed B–A crossing of the upstream family, the separately compiled read-only `GPTLead29MixedHitPuncture4D.gpt29_forced_mixed_puncture` supplies that original p with the exact partner. This still requires an exhibited crossing; no claim of unconditional positive-genus habitation is made.

### New actual geometry for the base-side turn

| Module | Contribution |
|---|---|
| 59 | `cdx25B_carrier_narrow_base_turn`: constructs the first actual regular annulus in the **half-width** strip of an existing carrier-only turn-ready chart. Keeps its exact Euclidean model, outgoing horizontal frame, determinant sign, and two separator inequalities (strict normal radius in the arrival leg, strict adjusted horizontal coordinate in the strip leg). This is geometry, not a new model postulate. |
| 60 | `cdx25B_leftStrip_margin` gives a uniform positive extension width for the whole compact horizontal face in the full original strip. `cdx25B_turn_exit_separated` proves global disjointness of the first open annulus from any exit model with the exact opposing strip/radius bounds, by injectivity in the one relative chart. |
| 61 | `cdx25B_exitFace_margin` establishes the actual margin from the exact full frame (including normal-disk edges). `cdx25B_exit_model_carrier_lift` lifts any such regular model on the existing strip into the manifold: carrier, exact-core, full outer collar, local-fill grope and **whole sphere framing** avoidance (including its boundary). |
| 62 | `cdx25B_raw_exit_germ_margin`, `cdx25B_exit_model_actual_parameters`: choose the exit span and normal disk radius small enough that the whole final vertical frame lies in the source identity germ of H. Choose R_out = R - 3δ with >1, positive separation and all radial bounds within the original band. Thus the endpoint is in the **exact native base chart** rather than only its transported centerline. |
| 64 | `cdx25B_carrier_vertical_exit_pieces_of_model`: precise **local** model instantiation, giving exact horizontal seam of the two pieces, native vertical outgoing frame, cross-piece separation, control rooms and all clearance. The last Euclidean exit-turn model is explicitly an input here; it is not asserted proved. Attempting the direct imported theorem initially failed in the external read-only `ChildBAnn_01B_ExitTurnModel4D` build (first error at line 359:33, linarith; further errors and no saved successful olean then). Removed that uncompiled import and verified the local lift with the exact model input. |
| 66 | `cdx25B_join_base_exit_pieces`: smooth the actual two regular pieces once supplied, in a chosen open subset of the *existing* native room, avoiding entire requested carrier, exact cores and sphere at smoothing. Returns a regular annulus with exact sphere and outgoing base boundaries, all closed/open clearance, and direct incoming 1/16-cap-radius bound. No extra smoothing-room premise. |

### Remaining mandatory work / no closure asserted

1. The external `ChildBAnn_01B` exit-turn model and the `ChildBAnn_01` lift still have no saved successful build at 21:44Z. The previous full imported attempt did not establish the model input in 64. The raw localized sphere and stereo-puncture geometry of `S31S_00D2B` / `S31S_00E2` likewise lack saved successful oleans at this check. Do not use their draft theorem statements as proved. The exact full torus-to-base seam-crossing and wide-shell corridor still need their actual construction and global cross-piece disjointness, not merely centerline homotopies.
2. On the actual same p and D, full `SpecV3` / `Cdx25p1ChildAPathSpec` plus actual ChildA are not supplied by 63/65. The external `R2B_09D3` and `Cdx25P1_42` remain uncompiled at the check. These files and the GPT29 third-slot supplier are reserved to their current authors; we did not rebuild or write the third-slot adapter.
3. The missing exact final endpoint remains `CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bB j)` on the *same positive-genus body* carrying the complete ChildA. The current pointwise output of 53 requires both an actual paired localized sphere and an actual full incoming annulus. Neither that pointwise cap on a legal positive-genus instance nor `CdxUltra25JointWideCoreEntry sep` has been constructed in this pass. No generalization to all legal inputs, no `k: 3 → 2`, no unconditional ChildB or new root closure claimed. As directed, auto-chain is not triggered.

### Build and audit

Final aggregate queued target:

```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_PositiveWitnessAudit4D
```

**Exit 0; Build completed successfully (4560 jobs).** All nine new target files have saved clean diagnostic traces. All 70 lane files pass the raw forbidden-token scan and <600-line requirement (maximum 537). The 11 new proof declarations yield the exact three standard axioms; aggregate includes the preceding 165 audited proof declarations (176 distinct audited proofs total). No bare builds, clean, or edits to frozen or other-lane source files.

| Source | SHA256 | Lines | Build / target warnings |
|---|---|---:|---|
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_59_NarrowBaseTurnSeparator4D.lean` | `de9ee2c34180f1f2bb5f5ada70c4bf723998a317b4ecf413bad8efbd5a446b40` | 137 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_60_ExitStripMargin4D.lean` | `ccb9d67d49bca93674ed4e8c09da905afa489b5b8fafeaf36d0f3037e7249f70` | 96 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_61_ExitModelCarrierLift4D.lean` | `fa3196e722d8b25e84c4e1e4c016fcb83e86a18a6fa72a95fd95bb17e0d9872f` | 180 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_62_RawBaseExitGerm4D.lean` | `93cb50968354574111d3285f3627825a298208ab93ee33cc4334598fef4694dd` | 99 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_63_PositiveSelectedBothEntries4D.lean` | `52d2951cd746e0d0fb6ce796a8b9f036bbc21f8a7b00f72eafd8e71bc6c4b34f` | 95 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_64_ActualVerticalBaseExit4D.lean` | `d2389c75fb342a73dc1d7ea79061b79fbe85663abb7ad13fa65b3bff78076a11` | 109 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_65_ReservedPositiveRegularExit4D.lean` | `1e5593339f1ce69761c0fbb8835946f3a328453bbb7e64aa8aedd17f78ec7ecd` | 86 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_66_JoinBaseExitPieces4D.lean` | `6d84996f09aa80319392f9e96f0d7bb065853a814341f357c7cd99757fa0e945` | 129 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_PositiveWitnessAudit4D.lean` | `7ff490bad5548a2218a8588cc53808d1589b64195a738179fa073d8741faf7ae` | 18 | exit 0 / 0 |

### Verbatim new aggregate `#print axioms` output

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_PositiveWitnessAudit4D.lean:7:0: 'Poincare4DModern.Core.cdx25B_carrier_narrow_base_turn' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_PositiveWitnessAudit4D.lean:8:0: 'Poincare4DModern.Core.cdx25B_leftStrip_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_PositiveWitnessAudit4D.lean:9:0: 'Poincare4DModern.Core.cdx25B_turn_exit_separated' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_PositiveWitnessAudit4D.lean:10:0: 'Poincare4DModern.Core.cdx25B_exitFace_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_PositiveWitnessAudit4D.lean:11:0: 'Poincare4DModern.Core.cdx25B_exit_model_carrier_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_PositiveWitnessAudit4D.lean:12:0: 'Poincare4DModern.Core.cdx25B_raw_exit_germ_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_PositiveWitnessAudit4D.lean:13:0: 'Poincare4DModern.Core.cdx25B_exit_model_actual_parameters' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_PositiveWitnessAudit4D.lean:14:0: 'Poincare4DModern.Core.cdx25B_positive_wide_both_entries' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_PositiveWitnessAudit4D.lean:15:0: 'Poincare4DModern.Core.cdx25B_carrier_vertical_exit_pieces_of_model' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_PositiveWitnessAudit4D.lean:16:0: 'Poincare4DModern.Core.cdx25B_reserved_positive_regular_exit' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_PositiveWitnessAudit4D.lean:17:0: 'Poincare4DModern.Core.cdx25B_join_base_exit_pieces' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### Live dependency handoff — 2026-12-07 21:57Z: actual base exit and raw sphere closed

Subsequent to the 21:45Z audit, the independent read-only `ChildBAnn_01B_ExitTurnModel4D` and `S31S_00D2B_LocalizedRawSphere4D` **did** successfully compile. The previously conditional local exit-model input of 64 is now discharged on the actual wide body in 67, using **their compiled 3D model and compiled regular lift** directly; the uncompiled general 01 wrapper was not needed. The raw sphere geometry is likewise constructed on the actual specified partner in 68. The following new data are not additional root-hypothesis adapters:

- `Poincare4DModern.Core.cdx25B_wide_vertical_base_exit` (67): Given the genuine punctured V2 sphere and actual `B,x,j` plus the legal handoff, constructs the entire regular sphere-to-native-base vertical exit annulus. Supplies a narrowed sphere on the same body with the **identical core and discCoreMap4D**, exact full puncture boundary and exact full native base boundary `(S1.B.base t.1).F (S1.ρ t.1) (euc2ProdToEuc4 (a_exit+δ_out • w,R_out • u))` with positive width and R_out > 1, all direct-carrier and exact-core avoidance, sphere open-framing avoidance, and 1/16-cap control diameter. Neither an exit-turn-model premise nor a smoothing-room premise remains. This is the actual base-side regular segment; the Stage-1 torus/base transition and full shell-side corridor remain.
- `Poincare4DModern.Core.cdx25B_wide_raw_dual_sphere_at_puncture` (68): On the **actual `B,x,j`**, constructs `Nonempty (S31SLocRawSphere ... t.1)` directly from legal upstream clearance and the body fields; no assumed localized sphere or dual-sphere factory. This includes its regular framing, finite double points and exact local sheet / hit geometry, selected sphere threshold, straightened base parametrization and raw puncture centerline. It is NOT yet the punctured V2 disk/cap with full framing and filled pairings.
- `Poincare4DModern.Core.cdx25B_reserved_positive_sphere_and_exit` (69): Gives a single existential positive-genus literal D, exact transported original p and i, complete preserved closed ChildA interior corridor and body certificate, **actual** localized raw sphere on D.B at its actual partner, and **actual regular framed B departure** on that same D.B and i. Requires no sphere, model or meridian exit as a premise. This is the strongest same-body witness in this lane so far, with p provided as an explicit original legal selection index. It is not the complete ChildA/ChildB double-cap witness; the conversion of the raw sphere into the necessary V2 punctured paired cap and complete regular connection from the native base exit to the wide shell exit are still required.

All three new queued leaf builds returned exit 0, with zero target warnings/errors. Build jobs 67: 4469; 68: 4465; 69: 4479. No source in any other lane was written. Total 73 lane files, all <600 lines (maximum 537), zero forbidden-token matches, 179 distinct proof declarations audited including these three.

| Source | SHA256 | Lines | Build / target warnings |
|---|---|---:|---|
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_67_WideVerticalBaseExit4D.lean` | `13c5a53a15ea31974a9282e1882371bab52cd9c76c78e58996f940413d3e7bd8` | 134 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_68_WideRawDualSphere4D.lean` | `49b2fe2cdddfa05464070d7a8679835076f29a1c9095cea8062d9c532433482e` | 63 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_69_ReservedPositiveSphereAndExit4D.lean` | `53b4dd1b8ad6844385343c88f1ee93d09537167160e7d90fac6c7d0cfd2a2fe3` | 75 | exit 0 / 0 |

Verbatim final leaf axiom output:

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_67_WideVerticalBaseExit4D.lean:133:0: 'Poincare4DModern.Core.cdx25B_wide_vertical_base_exit' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_68_WideRawDualSphere4D.lean:62:0: 'Poincare4DModern.Core.cdx25B_wide_raw_dual_sphere_at_puncture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_69_ReservedPositiveSphereAndExit4D.lean:74:0: 'Poincare4DModern.Core.cdx25B_reserved_positive_sphere_and_exit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**Final status remains OPEN.** Actual positive-genus raw-sphere and regular-departure data are now constructed on one selected body with reserved ChildA corridor. The full same-body direct ChildB cap (not just both endpoints), full ChildA path specification on this body, and original joint existential closure remain unproved in this pass. No decrement or root-ready assertion.

**GPT30-235 receipt (21:58Z):** Read-only lead Msg 30 confirms the original 09D3 task-235 failure and author-owned task-306 repair; no 09D3/third-slot duplicate was attempted. The latest 67 now has a verified exit-0 saved trace, not merely the 21:50Z draft. Read-only S31C_04B2B1 seam transition chart has also compiled; the full subsequent blending/torus-side annulus and raw-sphere-to-punctured-cap conversion still lack the necessary completed artifacts. The separately owned proof work is left untouched. This lane's direct actual base-exit construction and selected-body raw-sphere/departure witness can now be used with those subsequent geometric components as they become verified.

## GPT30 / GPT31-STEREO / GPT32-JOINT continuation — 2026-12-07 22:30Z

**Status: OPEN; no k decrement.** Continued from the actual 67–69 chain, not the obsolete shape-free factory or the refuted SpecV2. All files written in this pass use the exclusive `Cdx25B_*` prefix; the only coordination file edited is this receipt. No writes to Inv2, frozen files, the root, any other lane, or the third-slot supplier.

### Actual geometry added (not a final ChildB closure)

- **70–76:** retain the native first-coordinate support and the normal-preserving relative straightening that were previously lost at the 67 endpoint. The native chart is regular/injective on the entire retained product, including its seam and normal disk. Choose the base exit radius **R_out = R − 3e_band/4**, rather than using R − 3δ with an insufficient exported lower bound. The first narrow turn has normal radius ≥ R − e_band/2, the second exit has radius ≥ R_out with strict inequality on its open annulus. The smoothing room is intersected with the actual open native radial upper side. The resulting **full open base annulus** lies in the strict upper side of one native chart, the closed annulus lies in the weak upper side, and the full vertical endpoint is exactly in the native chart. Source center can approach the selected seam arbitrarily closely. All prior full carrier, sphere-interior and exact-core clearances and diameter bounds remain.
- **77:** fixed mixed-hit radial endpoints, explicitly conditional on the then-pending stereo profile. Historical intermediate, superseded for this purpose by 85 below; it is not counted as a new unconditional sphere closure.
- **78–80:** take the actual S31C seam chart and restrict its transition into the **same** injective native domain, not merely another injective chart. The full seam disk remains in the restricted open domain. A pointwise normal-radius separator now proves global disjointness of the open base annulus from any regular bridge whose entire image is in the complementary native radial side. Exported the actual 3D-to-4D model lift without a model-existence assumption.
- **81, 84:** relative normal thinning in the base-to-seam orientation fixes the full sphere-side frame and narrows only the entire outgoing disk. This preserves both image inclusions and every inherited clearance. The complete outgoing face can therefore fit into an arbitrarily small prescribed horizontal ball, not only its central circle.
- **82–83, 91:** exact full-parameter smooth joining of actual pieces with closed later-piece exclusion, carrier and sphere clearances, and controlled smoothing. The new pointwise final gluer accepts an arbitrary regular actual shell departure (including a narrowed inner frame), and either sphere-side normal orientation, keeping the literal final `(B.branch x).bB j` fixed. These gluing theorems do **not** produce the currently missing middle pieces by themselves.
- **85:** imported the now built `S31S_00E3` and `Cdx25B2_34` chain; the profile input is fully discharged. `cdx25B_mixed_hit_actual_radial_endpoints` uses `gpt29_mixed_hit_on_fixed_body` at a given actual crossing on the **same fixed D** to produce the paired V2 sphere, the native base annulus with radial separator and a whole outgoing frame in the chosen literal Stage-1 seam neighborhood, and the actual regular shell departure. Both full attaching maps are recorded, including the exact literal `D.Body.branch x .bB i` via D.hSelected. The base annulus avoids the entire wide-body union, and the open shell departure avoids the entire literal selected-body union via D.hEnv. The two ends are on the same Sph, D, x, i. **No profile, raw sphere, or local turn model is a premise.** A physical mixed hit and legal upstream data remain premises, not constructed by this theorem.
- **86–90:** actual seam transition estimates in the common native chart. The source point is chosen first; the radius budget is then restricted by the positive displacement-dependent function `budget A.t` before constructing the base strip. Thus the actual selected base exit has `R_out < 1 + budget t_src` and can be made small relative to its *actual* positive displacement, not a subsequently unrelated chosen point. The linear seam budget also accepts the torus model's outgoing radial interval `[1+3e/2,1+2e]` and positive angular interval `[3ℓe/4,5ℓe/4]`, with verified Taylor smallness inequalities. This avoids a premature independent selection of the torus endpoint.
- **92:** actual sphere-clear framed shell departure into the selected descent reserve, using the independently compiled Ultra relative thinning and descent-frame fit on the same B, x, j. Both full boundary parameters, entire open carrier avoidance, whole sphere-framing avoidance, exact-core clearance and native budget are inherited. Membership of the departure face in the reserve is **not** a proof that the whole reserve or the subsequent torus tube clears the actual body.

### Non-vacuity and remaining geometric dependencies

The given original-p witnesses in earlier modules 63,65,69 remain separate from the fixed physical mixed-hit theorem in 85. Neither of them exhibits a complete legal nonempty Stage-2 upstream input from zero hypotheses. The lead's Msg 32 reports an actual nonempty Stage-1 upstream construction in `CdxUltra25_PositiveJointUpstream4D`; the required parallel branch / sep / selected Stage-2 mixed crossing is still distinct. The original 09D3 task-306 failed and task-341 is author-owned; its complete ChildA supplier is not independently claimed here. No use of the impossible SpecV2, no resurrection of the earlier arbitrary-Body split, and no assertion that the Case-A template realizes all legal inputs. CaseASep's conditional crossing/self-plumbing findings are not an inhabited counterexample to the joint endpoint.


### GPT33-SAME-D-EXIT receipt

Read lead Msg 33: the independently compiled ChildALead_03 and Cdx25P1_52 now provide the full literal ChildA family on a single selected D over the original G and Sel. This is an actual change in the dependency situation, replacing the earlier 09D3-only blockage. The given-p positive witness must retain that D and CA, not choose a different family/body. The remaining ChildB geometry is still the regular torus-to-native-base middle connector. The same-body source p remains a given legal index, not an inference that every legal upstream input has a puncture.

Key reused read-only artifacts (source SHA256 at this run's inspection; verified successful traces with the three standard axioms):

| Imported artifact | SHA256 |
|---|---|
| S31S_00E3_MasterStereoPuncture4D | a816caeb58905b06d4901156f9052f384e18fb38b9d3e1ec88fa5555574ada8f |
| Cdx25B2_34_DualSphereClosure4D | b54739b6294b3b886927b9f5c92a6f8e1d8b27bf887d4f1d8bc4c7f272887e6d |
| ChildBAnn_02A0_SeamTransition4D | 2f866c492220148eded3eeb8e822d6f44e95be12796979b83b1741f39b08ecbe |
| Cdx25B2_40_NativeSeamBox4D | b7ff349a0fa6cc5247868c8fa0a4f01f82714fcd687f8ab6d51b5f5b0fe3ae36 |
| CdxUltra25_66A_ActualDescentFramedEntry4D | e787de89a5961012ac96d29028758033c416494a71d10aed08dac44438472322 |
| GPTLead29MixedHitPuncture4D | 33524c74520003145477177d211d0d22d826a98bab94f8de7010d370121b14f4 |

| ChildALead_03_CloseV15Slot3_4D | 30c9254661578f430c98f2db8646f104d13e605533155742d85c3991780f6367 |
| Cdx25P1_51_ActualSpheresAndBaseExitsOffChildA4D | 1bdbd4463656ed73eb175beecc6596a4e389aa7cc05d19dba633f546d12c7808 |
| Cdx25P1_52_PositiveActualChildAAndMeridianEndpoints4D | c96405c075f9c57e454f3b68301fea92f539fdd415d0df96bcf32b33ed0c8326 |

**93–96 compiled (initial aggregate exit 0; final warning-clean aggregate below).**

- `cdx25B_actual_budgeted_seam_ready` (93) constructs the actual V2 paired sphere and the actual full base annulus, with a literal common native injective chart, a compact two-sided product box clear of all fixed obstacles including the whole body and whole sphere framing, and the genuine seam transition with its quantitative derivative estimates. Choose the actual source displacement `src>0` first. The resulting `R_out` satisfies simultaneously `1<R_out<1+d_box/2`, `R_out<1+Est.ε₀/2`, and `R_out<1+src/C` for any prescribed `C>0`. The entire outgoing normal disk lies in the ball of radius `src/4` about `a+src•z`, hence the exact full framed face lies in the clear native product box. The original sphere is narrowed without changing its core or enlarging its framing; the fixed-obstacle box remains clear. The strict radial separation survives the actual smoothing and relative thinning. The readiness predicate names the actual `Sph,A` as arguments; it is not a middle bridge existence hypothesis hidden under a new name.
- `cdx25B_fixed_mixed_budgeted_ready_and_descent` (94) pins this readiness and the sphere-clear descent-entry annulus to the actual original mixed crossing on the same fixed D via the lead's exact puncture theorem, with the literal B seam equality and entire body-union clearance. Does not claim the full descent reserve is clear on an arbitrary selected body.
- `cdx25B_Aprotected_budgeted_endpoints_at` (95) takes the **already chosen D and its actual CA**, constructs the budgeted base-side pair on that D, then chooses the actual regular shell departure shorter inside the complement of the full literal CA framing union and the actual chosen base annulus. It supplies full boundary equations at both ends of the shell departure, exact all-body support (through the sphere-ready condition), sphere/exact-core/control conditions, and whole-departure disjointness from **both** CA and A. No body or ChildA is replaced. It uses the 51 proof's actual native-exit shortening mechanism.
- `cdx25B_positive_actual_childA_budgeted_childB_ends` (96) is the new strongest **given-p same-body positive-genus witness**. It consumes the compiled 52 actual ChildA witness on the original G/Sel, retains that precise D and CA with the full path-specific certificate, outer-corridor body certificate, and full ChildA core-entry family, and realizes the original p as j (strictly positive wide genus). On this same body and puncture it constructs the actual budgeted ChildB seam readiness, actual paired V2 sphere, and actual regular CA-protected shell departure. No stereo-profile, raw-sphere, base-turn-model, optional ChildA-factory, or arbitrary-body factory is an additional assumption. It is still a **two-endpoint** theorem: there is no proof in 96 of the middle connector or literal final ChildB cap. It does not assert that the ChildB base annulus itself is disjoint from the full CA family; the exact carrier and sphere obligations and the protected shell departure are what are proved.

**Exact residual.** At this check, the actual Euclidean phase-BC/seam-bridge model (`ChildBAnn_02A2`, `02A3`) and the requisite full torus-side tube (`S31C_04B2A2` or a verified equivalent actual wide descent-to-seam construction) have no usable successful build artifacts. These are separately owned active lanes. The compact fixed-clear box does not exclude the own Stage-1 thickening on its seam; the actual bridge must lie in its clear exterior and the actual torus piece must avoid the full body, sphere and all previous pieces. The `93` radial separator and linear parameter budget remove two matching obstructions, but are not a substitute for constructing that middle annulus. On the same `B,x,j`, 80/82/91 can consume the bridge and torus pieces once the *full* attaching-parameter equations, cross-piece injectivity/separation, whole body/exact-core/sphere clearance and control diameter are established; 91 accepts either sphere-side orientation. No final `CdxUltra25WideCoreEntryCap` witness at the positive puncture is asserted from endpoints alone. No unconditional `CdxUltra25JointWideCoreEntry sep`, literal old ChildB factory, or k decrement. The actual legal Stage-2 positive p must still be supplied by the separate upstream non-vacuity author. Since there is no completed ChildB closure, auto-chain is not triggered.

### Final warning-clean queued audit — 2026-12-07 22:44Z

Exact final build command:

```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D
```

**Exit 0; Build completed successfully (4671 jobs).** The saved diagnostic traces of every one of the 101 lane files have zero warnings/errors. Every source passes the raw specified forbidden-token scan and the <600-line bound (maximum 537). There are 37 new distinct audited declarations, and 216 distinct printed proof declarations across the complete lane. Each reports exactly the three standard axioms. This audits the compiled partial results, not a claimed closure of the still unproved middle connector.

| Source (under Poincare4DModern/Core/) | SHA256 | Lines | Build / target warnings |
|---|---|---:|---|
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_70_NativeTurnChart4D.lean` | `48ed5d3585334ea0df22de7b910963399c2b7fb3332e89e340184b65a5f2355d` | 103 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_71_NativeBaseChart4D.lean` | `dd3773d8c957ecf1e4377a45bfc7e631c743c5773c49303831c1951b7bcc6d66` | 85 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_72_RadiallySeparatedBaseTurn4D.lean` | `3b634af3b88dab5faaed1d353f4412182f6cb045c9818f8d6c77935a3d67840a` | 143 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_73_RadialExitParameters4D.lean` | `aa6c2ae944e19a6915833031effd231554f0487c1c4185c64487ade3279f4bb2` | 72 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_74_NativeRadialExitPieces4D.lean` | `7ee7db74387f2660504fb0f226c4d73e6797c9a842ba3aa33bfaf8228382cecc` | 149 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_75_JoinNativeRadialExit4D.lean` | `a35f31aa2adba2d4112d2c790b1cc6e2384989439ad4a90021f67984d88d6fb1` | 156 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_76_WideNativeRadialExit4D.lean` | `1f9517e3a68fdf24a1556522e811700e2173b18d95a07d91b5a9f4fe4190f0ad` | 165 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_77_FixedMixedRadialEndpoints4D.lean` | `a6c3f36d8125a04de384df4f050d7c22aa5517d90e54bf6d4b63a3996046a171` | 91 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_78_CommonNativeSeamChart4D.lean` | `bb0e25928278c79e748a0790f99cbf6dca2c2e769e95cd58bb2a9f725aa9ad27` | 108 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_79_ExitTurnModelLift4D.lean` | `486e8f62061412bdd6100b281d864de502fe38f3228e38525e4d50b3c0218b4c` | 90 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_80_NativeBridgeLift4D.lean` | `6999ae0481fca47e0ce43e2503910acee5b1a9d2a68c4baac811ec76990fb5c4` | 49 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_81_BaseOuterThinning4D.lean` | `5cdf00f5a1427538c8cc8e0e1290fbcf0e5a723827818aebb2a46bab0216b62b` | 158 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_82_ThreePieceIncomingJoin4D.lean` | `ba8fed9c6e84a4e1960dfe3a4fdf1b83bbd90bb0136f13d6847fb6376a816ff6` | 113 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_83_PointwiseThreePieceCoreEntry4D.lean` | `71b9c5efcd1700e17c64f9febc5554d1907a8adf33e0cea7a14a499ed488832c` | 111 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_84_FullBaseExitFace4D.lean` | `c60711ddc17af03eb599f3c002c16580168ef064d520ae2bbc0e0b652a2d8e2b` | 62 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_85_ActualMixedPairedEndpoints4D.lean` | `26765f4e61528cdff3cecba7791703bf8092d7b5e9d2329650e09dafcff28d19` | 123 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_86_CommonSeamEstimates4D.lean` | `35d90eac7d3705fe843795be815a63101e6d9201a5b4ef56ec4411ef4873efd1` | 74 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_87_BudgetedCarrierBaseAnnulus4D.lean` | `0efafa479daf685ae56c57397f80808f245cff7cbae09761c786c18ac18e66af` | 220 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_88_BudgetedNativeTurnChart4D.lean` | `724cee43c2b802b621a3456fae7854475e825d864b2c82d4d5e2e17cce9145fb` | 220 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_89_WideBudgetedNativeExit4D.lean` | `e4d82d2e4c87eced1f80db2fe4cf8505b96da6f63e85b1aa86e5d618d9d869eb` | 118 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_90_LinearSeamBudget4D.lean` | `86a59600eefa276335bc9eff856c1b217aea267c58e7225f6c338b29a11d08d0` | 74 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_91_RegularExitCoreEntry4D.lean` | `f225af32cb8776daadbe7a7a5ae831402dd928a76ec6545e93b2620922f9bb7b` | 152 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_92_SphereClearDescentEntry4D.lean` | `902d8027787b16f42af457172b037e3578022dbc5d6161232e702fdd5743195e` | 102 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_93_ActualBudgetedSeamReady4D.lean` | `0d0650ffcf95d1290c3f06352601fbdbf83bafb2d96b7727af6f27405c077be3` | 172 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_94_FixedMixedSeamAndDescent4D.lean` | `959b83174a6253ee5e76f4b9c288d4a060967662a7736d5cce2871173b7925c4` | 79 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_95_AProtectedBudgetedEndpoints4D.lean` | `7ff7bfb39f6bb55916ab5de8ef4d43e11ab0e080b6bc2cb24231e2d058b17eec` | 94 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_96_PositiveChildAWithBudgetedChildBEnds4D.lean` | `4b7a4f052ea2544d3389e6465049c847364efc9ce5d18f08b836fdd4cf4c8a7a` | 65 | exit 0 / 0 |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean` | `e3f8246362d78df8f84445b4bd37bdea51e6081865e1b7fec75b1a4d16f36afa` | 70 | exit 0 / 0 |

Verbatim final aggregate `#print axioms` output:

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:33:0: 'Poincare4DModern.Core.cdx25B_carrier_turn_ready_native' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:34:0: 'Poincare4DModern.Core.cdx25B_native_chart_of_sphere' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:35:0: 'Poincare4DModern.Core.cdx25B_carrier_narrow_base_turn_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:36:0: 'Poincare4DModern.Core.cdx25B_exit_model_radial_parameters' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:37:0: 'Poincare4DModern.Core.cdx25B_carrier_radial_exit_pieces_of_model' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:38:0: 'Poincare4DModern.Core.cdx25B_join_radial_exit_pieces' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:39:0: 'Poincare4DModern.Core.cdx25B_wide_native_radial_exit' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:40:0: 'Poincare4DModern.Core.cdx25B_mixed_hit_native_radial_endpoints' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:41:0: 'Poincare4DModern.Core.cdx25B_native_seam_retProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:42:0: 'Poincare4DModern.Core.cdx25B_common_native_seam_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:43:0: 'Poincare4DModern.Core.cdx25B_native_radial_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:44:0: 'Poincare4DModern.Core.cdx25B_exit_turn_model4D' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:45:0: 'Poincare4DModern.Core.cdx25B_lift_native_radial_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:46:0: 'Poincare4DModern.Core.cdx25B_baseOuterWidth_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:47:0: 'Poincare4DModern.Core.cdx25B_baseOuterWidth_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:48:0: 'Poincare4DModern.Core.cdx25B_baseOuterWidth_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:49:0: 'Poincare4DModern.Core.cdx25B_baseOuterThin_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:50:0: 'Poincare4DModern.Core.cdx25B_baseOuterThin_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:51:0: 'Poincare4DModern.Core.cdx25B_relative_regularBaseOuterThin' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:52:0: 'Poincare4DModern.Core.cdx25B_join_clear_to_next' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:53:0: 'Poincare4DModern.Core.cdx25B_join_three_clear_to_shell' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:54:0: 'Poincare4DModern.Core.cdx25B_wide_coreEntry_of_three_pieces' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:55:0: 'Poincare4DModern.Core.cdx25B_full_base_exit_face_in_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:56:0: 'Poincare4DModern.Core.cdx25B_mixed_hit_actual_radial_endpoints' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:57:0: 'Poincare4DModern.Core.cdx25B_common_seam_transition_estimates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:58:0: 'Poincare4DModern.Core.cdx25B_carrier_base_annulus_radius_budget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:59:0: 'Poincare4DModern.Core.cdx25B_carrier_turn_ready_budgeted_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:60:0: 'Poincare4DModern.Core.cdx25B_wide_budgeted_base_segment_in_room' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:61:0: 'Poincare4DModern.Core.cdx25B_wide_budgeted_native_radial_exit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:62:0: 'Poincare4DModern.Core.cdx25B_linear_seam_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:63:0: 'Poincare4DModern.Core.cdx25B_wide_coreEntry_of_regular_exit' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:64:0: 'Poincare4DModern.Core.cdx25B_actual_sphereClearExit_into_descentReserve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:65:0: 'Poincare4DModern.Core.cdx25B_actual_budgeted_seam_ready' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:66:0: 'Poincare4DModern.Core.cdx25B_fixed_mixed_budgeted_ready_and_descent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:67:0: 'Poincare4DModern.Core.cdx25B_budgeted_seam_ready_clear_body' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:68:0: 'Poincare4DModern.Core.cdx25B_Aprotected_budgeted_endpoints_at' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_SeamContinuationAudit4D.lean:69:0: 'Poincare4DModern.Core.cdx25B_positive_actual_childA_budgeted_childB_ends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**Final status: OPEN; no k decrement.** Positive-genus given-p same-body full ChildA and actual two-ended budgeted ChildB geometry are now verified. The exact middle annulus and complete literal ChildB cap on that same positive puncture remain unproved. No unconditional joint existential or root closure is claimed.
