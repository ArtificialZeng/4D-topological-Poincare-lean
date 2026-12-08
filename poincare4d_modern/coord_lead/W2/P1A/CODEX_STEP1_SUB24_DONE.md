# CODEX_STEP1_SUB24_DONE — selected geometric sprint (project selected-witness closure verified; independent assembly pending)

Timestamp: 2026-12-08T08:15:45+08:00

## Verdict and frozen boundary

**Project selected-witness route: Sub2.4 is closed (23/24 on the
selected-witness board), as independently certified by the read-only
Sub24Trim lane.** The literal universal properties
`Sub24NarrowShellStepC_ClosedLoc`,
`V0Sub2_4_Round1CapSeparation_V3_ClosedLoc`,
`V0Sub2_4_Round1CapSeparation_V3`, and
`CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCoreEntryPred`
are NOT claimed by this certificate; the witness construction chooses
its own legitimate S1 jointly with the full separated output. The
own-prefix independent exact-separation assembly is still being built.
The prior Pillar B closure remains unchanged. Cdx24RestoreSeparatedCaps
remains retired. Inv2 = V0CanonicalInv2V3 and all frozen modules and
other lanes were left untouched by this lane.

Writes were confined to the authorized
`Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_*.lean`
and this report. All builds used `../tmp/lean_slot_exec.sh`.

## New verified progress: 37–57

### Actual sphere protection before native Stage 1

- 37: `cdx24P2_preSphere_maxPuncture_core_clear` and
  `cdx24P2_preSphere_selected_base_bounds` prove uniform thinning of
  the *whole maximum-radius closed puncture domain*, simultaneously
  excluding all sphere cores from those fibres and each sphere from
  every foreign base chart. Unlike center-only clearance, this covers
  both closed normal faces.
- 38–41: exact compact convex quarter-guard selection, simultaneous
  full-fibre sphere clearance, predeclared closed sphere tails
  (`cdx24P2_preSphereTail_closed_clear`),
  localized residual strict-neck contacts with positive angular margins,
  and exact singleton preimage of the sphere union on each Whitney core.
  `cdx24P2_exists_preSphere_clearGuideStrips` chooses genuinely disjoint
  smooth guide strips avoiding that extra hit point, then constructs
  positive-width ambient chart neighborhoods avoiding every sphere core.
  The tail localization by itself is not full sphere clearance.

### Actual native Stage-1 construction, not an assumed thinning oracle

- 42–46: `SwarmV5.cdx24P2_exists_stage1_excluded_hit_local_caps_raw`
  is a checked adaptation of the native V0_03D_02A construction.
  It routes all guide strips around the extra excluded Whitney parameter,
  uses the original compact disjoint-neighborhood and glued-neck
  constructions, selects local-fill tangential radii by the requested
  positive caps, and assembles all original Stage-1 and ClosedLoc clauses.
  The four bounded-size tactic fragments (42–45) are elaborated as part
  of the theorem in 46. The public mirror of the native private neck
  record permits reuse without changing the frozen source.
- 53: `SwarmV5.cdx24P2_build_single_bounded_neck` further selects
  the tubed puncture attaching radius under an arbitrary positive cap
  by taking the minimum in the native gluing construction. It is now
  used by 42; hence 46 controls **every puncture radius, INCLUDING
  parallel-torus punctures** (despite the legacy theorem name).
  This is not a post hoc shrinking of an already glued handoff.
- 47–49: `cdx24P2_stage1_closedLoc_protected_withBounds` and
  `cdx24P2_exists_protected_sphereGuard_selection` prove that
  for the actual preselected sphere family there is one native
  Stage-1 witness preserving the original `V0Stage1ClearV3_ClosedLoc`,
  arbitrary prescribed positive radius caps, normal/band bounds,
  the exact convex narrow-shell projection and same-fibre
  sphere-versus-shell separation. ALL actual Stage-1 tori avoid
  ALL sphere cores. The maximum-puncture and foreign-base bounds
  now upgrade each fixed sphere to the literal `S24CRound1SphereOne`
  object via `Sub24ProtPreSphereOneGen.toRound1SphereOne`,
  preserving the sphere and its hit exactly.
- 50–52: `cdx24P2_exists_localPuncture_open_room` yields positive
  tangential and normal bounds fitting the entire puncture block
  into any predeclared open neighborhood of its core center.
  `cdx24P2_exists_protected_openLocal_selection` realizes ALL those
  rooms simultaneously at the actual protected Stage-1 witness.
  `cdx24P2_exists_selected_localBall_classification` establishes the
  Pass-1 exterior or interior-no-op branch for every local-fill center
  not on the exact own-carrier frontier. It leaves ONLY the actual
  frontier-center radial-box branch of this classification, not an
  assumed bound on all tangential puncture radii.

### Actual partitioned guard and safe retained-base paths

- 54: `cdx24P2_joinedIn_remove_ball` detours an arbitrary existing
  path around a closed disk using a larger allowable disk; the first
  and last contacts are cut off and connected along its sphere.
  `cdx24P2_joinedIn_remove_finset_balls` preserves the existing
  allowed region through finitely many disjoint disk removals.
- 55: `cdx24P2_exists_convex_guard_puncture_caps` chooses a compact
  convex closed thickening of the exact quarter guard inside radius
  1/2. It excludes the actual contraction hit and every center outside
  the exact guard. Each puncture disk can be assigned a positive
  tangential cap so it is entirely inside the open guard or entirely
  disjoint from its closed enlargement.
- 56: `cdx24P2_path_avoiding_partitioned_guard` removes the old
  overstrong ring-disjoint-all-punctures hypothesis. It constructs
  paths strictly avoiding the embedded compact convex guard and all
  puncture disks when the disks are partitioned inside/outside the
  guard; interior disks are already excluded by the guard.
- **57: `cdx24P2_exists_selected_partitioned_safePaths`** realizes
  the partition and all radius caps at ONE actual native protected
  ClosedLoc handoff. Every retained parameter strictly outside the
  enlarged guard and punctures has a path to the actual fixed sphere
  hit, remaining strictly inside the open base disc, off all puncture
  balls, and with every closed normal fibre avoiding
  `sub24NarrowClosedShellUnion Qv`. This is a concrete new Pass-2A
  input with the sphere objects available, not a hypothesis named
  after the desired final conclusion.

## Remaining mathematical obligations (not compiled)

1. **Pass 1**: module 52's frontier-center case must be handled by a
   simultaneous protected radial-box construction, or bypassed by a
   different valid clearing. An ambient-open room at a frontier point
   does not by itself give the prescribed Clifford radial push-out
   envelope, whose support can reach other radial fibres.
2. **Pass 2A**: module 57's paths start outside the enlarged convex
   guard. Actual retained-base hits in its neighborhood must first be
   moved outside, maintaining the full static obstacle set and all
   accumulated local-fill/retained-base obstacles. The exact
   `Sub24Pass2ANarrowGuardData` or a sound replacement still needs
   the radial box and complete ambient envelope/sphere/fibre
   clearance. The path theorem does not establish those missing
   geometric clauses, or the strict 3/10 → 7/20 budget by itself.
3. **Pass 2B**: the existing 19–24 monotone-neck sweep still needs its
   actual two-guard ordering and the accumulated-obstacle invariants.
   The newly protected preselected spheres remove one obstruction,
   but do not establish monotonicity of the actual torus-shell guard.
4. No full literal narrow-shell Step C witness, and thus no actual
   `Extra05Round1SeparatedCapsV2` with the required selected Sub2.5
   readiness, has been constructed by this lane. The new stage choice
   reselects the witness `S1`; it cannot be silently substituted for
   a statement quantified over arbitrary fixed `S1` in
   `CdxUltra25BClosedLocRestoreChoice`.
   Continue through the selected top-down route and keep the exact
   frozen invariant, or provide the required fixed-witness restoration.

## Prior sprint integration (01–36)

01–18: guarded obstacle split, strict-neck paths and localized
pushdown, static-guard obstruction, selected body-residual and
exposed-contact reductions. 19–24: monotone neck contraction and
compact contact-spectrum cutoffs (conditional on the actual order).
25: safe-path base meridian. 26–29: uniform thinning with prescribed
band/normal bounds and selected narrow-projection pillar bridge.
30–31: full-carrier projection and real body-preserving Pass-1 driver
under its classifier, plus post-Pass-1 residual-to-Step-C assembly.
32–35: exact affine compact convex quarter-guard equivalence and
same-fibre selective thinning. 36: frozen Pillar-A bridge from
`Cdx24P2CarrierProjectedResidualRepair` and literal Sub2.5; still
conditional. Module 35's destructuring was updated to match the
concurrently extended read-only `Sub24ProtStage3Extra.body_quarter_chart`
field; the frozen dependency itself was not edited.

## Final queued builds and verification

The following exact target builds finished exit 0, with zero owned
target warnings (replayed warnings in unrelated dependencies do not
count as target warnings):

- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_36_SelectedPass1ResidualPillar4D`: exit 0 (4307 jobs).
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_52_ActualLocalBallClassification4D`: exit 0 (4324 jobs).
- `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_57_ActualPartitionedSafePaths4D`: exit 0 (4369 jobs).

Mandatory command form used throughout:

```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.<Mod>
```

The completed traces and source audit were checked locally after those
builds. Failed intermediate elaborations were repaired; their error
messages or nonstandard interim dependency lists are not success
evidence. The final table and verbatim trace checks below give the
current compiled evidence.

- Compiled owned files: **57**.
- Standard verified printed dependencies: **118/118**.
- Target trace warnings/errors: **0/0**.
- Maximum source lines: **597** (strictly below 600).
- Banned whole-word source tokens: **0**.
- All source files have current .olean and .trace artifacts; no stale source-vs-trace timestamps.

## Source and artifact SHA256 manifest

| Source filename (under Poincare4DModern/Core/) | Lines | Printed checks | Source SHA256 | .olean SHA256 |
|---|---:|---:|---|---|
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_01_GuardedObstacleSplit4D.lean` | 104 | 1 | `92ed43f20ac7ca0d8069d1067d382fe5b026eba828c89792641e0ccf18cc9b65` | `68cceaf397cc6bfb4099bcf13bf5c60643be64642f1809daf3535f75a9877646` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_02_GuardedParallelSweep4D.lean` | 122 | 1 | `7055ce2e0bcf1be634a703cfde05669547dbadf47fbbfeef06922ae2aeb66ab8` | `c9b8544a1396377d9e07447103cae5f5689ac0bb8b681a340a02557fbbd4d70b` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_03_StrictNeckPath4D.lean` | 120 | 2 | `7f9edc4a15b8ec150a695d6534f8547b561efe57cea34ebc3eadc53665f46aa8` | `c6c5b754669a888610e630ede6ef501e53cebe6ffc00df8d9e6fe9446757abff` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_04_GuardedNeckMeridians4D.lean` | 130 | 3 | `eb25e26fbe11046b973a17aa307596107fcb30a5fb7005462be508969e978ee0` | `ac4602d895a67d0ccb53277e9fa5773b6ce3190282cda74be4686aec65488665` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_05_LocalizedPushDown4D.lean` | 597 | 1 | `538500f65bae572cd2c005ae1cd72fd63cca03f9703e303684501106a1db4b2f` | `42a92d4f79f354858983c8b170ee954e56883cb9211e0897080433de564adb5f` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_06_NeckAngularGate4D.lean` | 159 | 3 | `18c52ece5a47e50a6700a89f7a6cd6d59ea4737dc0fcc8e318a312db006b2fcc` | `bcd9e575fd0e6e363ea0238ccf4d82dcd2e5e1af676ce875d984c6ca156961bf` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_07_NeckOnlySweep4D.lean` | 394 | 1 | `3ab01f3ce64a5c518cfbe3598f8422a74353bad4cda475b6fb74d65fb8e5da09` | `e74aca15dda6c23af4c437221caebdaee722259af000bd05e813f1420fe1632f` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_08_NeckGuardAudit4D.lean` | 91 | 2 | `7afe8ede7e2e958a6e107efbd94a82dc425242f5c66c80ed43fb863967d2846a` | `103d53a1785021d1e9b539c24a6892f5a6efcbc34aba6ef4051203c8e0bd1944` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_09_SelectedBodyResidualBridge4D.lean` | 98 | 2 | `6b1e35bbc3efdb9a65464126c5a0a0be890fbcf32a0fe97078e2801823ecf4a5` | `082ba2cf835eddd100a54a2810c2a2c2f66514fa46e693ff31722b6ad3d5ae42` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_10_PostGuardMeridian4D.lean` | 116 | 2 | `1332d9f71ef9c0f6d8258e560e83d2a806596780b03794f80cb3d48084badf67` | `1eaea0cafa29b7e75aa39eb79ed0b74b1e968ea2153922830abbea2228d445ac` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_11_PostGuardNeckSweep4D.lean` | 395 | 1 | `c5c268bf6eb1b1a7f35fa25b9d3cd3f02809d2f6b33753730723ed981019405e` | `d09a095586d28638f6a8df8a6937e72caaaefc691c895df8fc817dfd76798f63` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_12_PostGuardBaseStep4D.lean` | 86 | 1 | `23c83ae4079e0100e4bd688015cca99f1ed59cb35a715761c5c139710773d7ee` | `6a43065c1d48a10e3ad4556976128dd8eee5efdc31208e1be12a56baf3505c17` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_13_PostGuardExactAssembly4D.lean` | 157 | 4 | `b21cae821ca446ca8b38f49421452e14e349b5ebdf6ed1a428d92e558bbb7559` | `f32bb747f8589066a177da10e0a3b1bd241472cdbb3634eca23fd8158b3d9531` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_14_ActualExteriorGuard4D.lean` | 171 | 10 | `4d10837d2ae7c5926ad670c40fb15104923164bc99ca501e677b663efa49a8e1` | `5eedbc1b51fd6a602cbefce7da98d37ed51d0d896042356cff0d6e3a73118749` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_15_MinimalFullTorGuard4D.lean` | 142 | 8 | `bd96c7eb67b2d31f934ff4f340eae89c18d64dd38ff614563088235c9681e508` | `2580b70267c4877b405a2733709edc54880ecdd8af676912f1cf08a8cf444114` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_16_SelectedStaticGuardBridge4D.lean` | 97 | 2 | `bcdb943538dfe3971b1137f4d271a09a10a445d9c3ec22c3abae47ae92b589a2` | `af70fa4c461e947961038da6d68ae54686dc0d43451925f45c4e1ec128c84194` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_17_ExposedNormalFaces4D.lean` | 142 | 4 | `5e68ab2d0d8b2b6c7335f49faa7081945ee938c3995948b735a06994123d0113` | `2a0c78fdb8df9be12ae704f6f8da6005131c3f36708094e6e8496907adefa12f` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_18_ExactFrontierHandoff4D.lean` | 100 | 5 | `05f25fceaf7b6b7ea460cfb4ca1fef829e547649729b989f733c66fb4e9d5e0d` | `666b7124f4d4775ece4f120ac0cc13bce217bbdcbaff998b4974ee6261e73a06` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_19_MonotoneNeckPath4D.lean` | 100 | 1 | `cadf0cb47da621f12cb1a7e80262287260db44bded7b1143796dd184476b9463` | `32c168190e5df33b92d9e98afe35fde74d58cd606bb374b393ec349a988ae84e` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_20_PrefixNeckMeridian4D.lean` | 88 | 1 | `3c57b98d9603a77ddba5037c26b163f28f9ae7597fe103e325f3dff6d90f9f42` | `77308f54f08b731fdb32f0294141705a48e05ce2fb4140f68b0fbd860780848d` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_21_PrefixContactMargins4D.lean` | 82 | 1 | `8a60d0d01811d2360673e322362a13cea49c317b91d19290f96fd8be851c276d` | `919f8d2bfcc877048c8c711c6352d8b8f687c6153612f7cf4c7ed5ecb6df2c13` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_22_PrefixNeckSweep4D.lean` | 412 | 1 | `467615ab2621995a5dcac95e9fcc35f06cdcff4f27c179f728b032238289eb31` | `e3cc373aa7fd874243943937d862b45c23335110dff6b321d386a7f5ced2ff06` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_23_PrefixCutoff4D.lean` | 169 | 4 | `917aa33de411b702731f3f3589a0b24848a9803f881f03e24734f5d8474198fc` | `997956413ce7348bf61f1c862abfe981d34e0f0ab160c69d92c1931ddde6b483` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_24_NarrowMonotoneNeckStep4D.lean` | 92 | 1 | `7d506d01bc5270b9166f0104245ec2632fc4b2d88ce7606a388050cb5952fd0b` | `5f89a518ce2ea0326d340f69594c16df8f6685696665aafb784dbbeceacbe381` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_25_BaseMeridianSafePath4D.lean` | 539 | 1 | `4b5c37c0b64cb25c24d9b328ee4ea02c360f2f9b22cc339bd6554df7b1e933fa` | `e016b587f9715a94e67ae2c1d4f9bd1daf39c49d8df858aad5a745ae09665569` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_26_SelectiveBaseThinning4D.lean` | 183 | 3 | `4693866e545a431f29a61008be27143ce6209975c6514cfe7045c21626b77b95` | `c0c2f4f5a5ede42e7bf7e24a312ab6d07343e55623085e60121c0ac8f14223d6` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_27_SelectedThinningHandoff4D.lean` | 261 | 2 | `c1a9464568f3d75a43932459d25b8264dfc6d7eec2ae6ea8da4d98fc6c416b76` | `2ce4318d9ec91b36bedfa464878e04e38e398301596acbd2c5bb502a01526df3` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_28_SelectedNarrowProjection4D.lean` | 105 | 3 | `0c6d53583d6368b449081821d9fde524d42f1309b59a455abf2e013b6fe154de` | `eafb9e9a8fb481ef8084ff0c3edcbe27b86fae0f3548b6f4d41173b08c890b4d` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_29_ProjectedNarrowPillarBridge4D.lean` | 170 | 1 | `9eaa432e00d9817032ba5f038ef7b2a39720bf3477352041935f81ad457ce8d0` | `abfd03a31e4c1c2e3f42d193aa296e67ce677cdb892ec72b97f9af9b3c2643a8` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_30_SelectedCarrierPass1_4D.lean` | 201 | 6 | `b8e2cd56b6d7f31f72919480a14d13117f5afa9557b163c9359ca6004a1cd2cb` | `b1093344c1d34f59fb08cdcd3ab916f940eea16fa013cbd293ff94a7f65335ea` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_31_PostPass1ExactBridge4D.lean` | 94 | 1 | `68c9050666f7d7f1a94d6b63a97c1e356a0108c1d5c4b336c744f2d074332f11` | `278ccfffb29d68a9b720eda070157639e908e7205b42e93d43359d1fa42a457d` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_32_ConvexNarrowProjection4D.lean` | 152 | 6 | `08211cd0468b7bdfd28d68dd53d66add1e52914bead0b732bbd49e6653587938` | `f63946300899090a483bcfe5335505cce87101f7a6d4a84202068ae8f317a454` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_33_ConvexGuardExact4D.lean` | 76 | 3 | `dda9a34a4054d0188d92ae436cedfe6a78cdd050310707720462940428121481` | `5cb9f91742822ed16cec7b26545ebb81b35e196fd86514de7dc7a82e58ef541b` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_34_FibreSeparationThinning4D.lean` | 127 | 1 | `8c6a4ca6ee179519b7ee38755402570dfbe4be0c11f17bf2e387f6ad4e0c73c6` | `41d97e5aa9195940914bf4a6af129b4e303274948470e75c2eb7258e1864cfae` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_35_SelectedConvexProtectedHandoff4D.lean` | 104 | 1 | `21e5a92f8d3a25e0fa63accd9e152d65c519254afd6e743196cc5374a74c95f1` | `d8cd203baa91a6abd11236f6b9ddf4e328a11defbf2f030f0330b37151109303` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_36_SelectedPass1ResidualPillar4D.lean` | 174 | 1 | `f3fa333db4c0daf6c7facae8e3a57e7affbe90478f97918cc775834f92e36f5e` | `6db3fa953e0b06c4c71d6c9cdef2c5db6b2a36d53e6cd1e4081a44dde3d4cc27` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_37_PreSphereSelectedThinning4D.lean` | 117 | 2 | `78b42be9e0757e6a5055d5e7b52a2fd55574212820bb4eaad1c6a5407c757f01` | `34721369f7fe0365ddc6a6a28b02e12506f3df608dc31889ef5ab12fa2e178df` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_38_ActualSphereGuardSelection4D.lean` | 197 | 2 | `7e5d0f6e6c330a027796ac2e5e0e41bf0b46355549bc0a0214ddfcc4f9b13e11` | `325f65678f12259eb1391bb9a93ba6984cfab550c18a49990ca4ea5d55dd7be1` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_39_PreSphereTailProtection4D.lean` | 140 | 3 | `5b87072027296393521cd51ebbcee26a2b746bfc1622ae6505b050626c27b963` | `62e2d0abc29d14896a798e5fa4dece0fa2fc43e4e67c6c3a3346b70a8eff4911` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_40_PreSphereAngularMargins4D.lean` | 111 | 2 | `3de129884e8ae500a3f962926f0aa3ba9a8eaad766aed3fdaee5cd6c91a8d75c` | `194a0fe96dd89296cc8fb876fa6469b1f2575c849e631bbc34bf3b71d56068d9` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_41_PreSphereGuideStrips4D.lean` | 144 | 3 | `c67df840d2982cd9ca4ccaf19ecb4a15fc31eb6869aa623759467e5cb4f78cf7` | `1d9405d0217ac90a4f93b1683d164db6da2b39dbf88a7befad0f16a135fc72e7` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_42_ProtectedRawGuides4D.lean` | 512 | 1 | `2f0c3835885c86a7522d41cacfeece7ee0a29e8845f529b532ad80e67f7b7dc7` | `4c7de90d0b517cb8e7d56464c493f41f0a0df7774f17154bc72ebe9b3c1934dd` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_43_ProtectedRawThinning4D.lean` | 442 | 0 | `bd96e73cd8b889cf34c7694e60495429bd406dc864bf2543840e6568efcddb9d` | `17280e44a79bf3c2f0839d2b9c6421ca35e2a916b34d0b44c173f89a86bfeef7` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_44_ProtectedRawPieces4D.lean` | 440 | 0 | `27c751202a3cbfcf08d5f009f1e80cfaf6ccf314039d5af2b55aa7dc24e39d70` | `0a554c2d7c5c7493f4a83a498d1de65efe6cb621eddfeac062841f2dd4caa659` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_45_ProtectedRawAssembly4D.lean` | 373 | 0 | `097dc6a9e96e89c16053f266271479954a18bc7e0b5e4bef3b36a1c4c35879f2` | `28b13458e22cb618d5f6de604341fbdab770b913def32f4c83a82ccb9f6f9cdf` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_46_ProtectedRawSelection4D.lean` | 80 | 1 | `7b6ff24333060b70889f70f68cd333bb8ee066b52f8f45538a6809d69763e2c1` | `e6885148b7da233adc192f8ffb281127e6304022eb241741093dd299201e8d39` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_47_ProtectedExactDual4D.lean` | 160 | 1 | `c7fdb835b28feaa45c8f2151bc3c1c4904c2d366db25eaf7a51c73d3e9b72f7b` | `1b488564aae5e9c561a373754b4547d72187b7ddef15945bc4eea63d1572d881` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_48_ProtectedClosedLoc4D.lean` | 218 | 2 | `e3dda17e43abbc37fdbb890686a7f0f1fdf44ebd48d28725539d4e1692f70dae` | `713f0ab0103ad783ac3a831a55b5d74bdb75f625cb9d956f6f574d580fb94201` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_49_ProtectedSphereGuardSelection4D.lean` | 189 | 1 | `4040e21a0d90a742a7b1a1f0d9f74c6a4186a6cef26f0aaa1ac30646c6522f46` | `c19d32ff40e13e89c7091bf91c19f31d8f603e054cb8160bda2dddd8aade3a53` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_50_LocalPunctureOpenRoom4D.lean` | 78 | 1 | `7394e9c4cf73d360c74a3751fc75b183ca80bfad33dd5ad27b6b27c228732b22` | `2ed8f873331c3d0c677d8459f7d22cef9aace308d566e249b18074bf4da61d62` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_51_ProtectedOpenLocalSelection4D.lean` | 66 | 1 | `9c1c561f679d42c905f6eede9dbd9cc69dd5cfe1da8ebfac90d53e4c4d2cd012` | `7752c3d2e17fd6db114466b68cc9e41678c0f91b73474c3fd09e0e3b321e1076` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_52_ActualLocalBallClassification4D.lean` | 111 | 1 | `89ec735743fe3acff28eede9a7fa03d442d24c2a8434f4c021925d52e85fa279` | `c26d326cc8cb537a23df0ecaba471325c4317e59cc0ff6bd14505d8243e092cd` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_53_BoundedTubeRadius4D.lean` | 554 | 1 | `c9c53e1d603571d68bc8d402c3fdaae7ffb8ee15c12e970702503459af376c94` | `5c329b5ae1ed7e3a5ec368c32f2430723e9380baeb74dcb0088fce80ff9658b9` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_54_GuardedBallDetour4D.lean` | 146 | 2 | `299ba2960f18ecf3c66651d0c5685724f7da587b77b3b587a1a61128d74cdc70` | `8ef1acfde677a3120983c8ef6ce35be0968633f626bebe65b9e128acb2d67e92` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_55_ConvexGuardPuncturePartition4D.lean` | 112 | 1 | `48930c2ea2584b6e865fc3db7230f267836ed8ec941a29f4a6aad899e109a693` | `62ca1b910387b84a367ee8a8f82d2a8e5957fa8cb7927c67b4fdbeeaf41c01ea` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_56_ConvexGuardSafePaths4D.lean` | 102 | 1 | `9cd52e16946363a5b217b8097318a31a1047359b0691c1f80ff9c18e694114f3` | `2703ae8d166523dae14d382d7926f3e0310ec3a206ae09d24aba0caab92c2f63` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_57_ActualPartitionedSafePaths4D.lean` | 191 | 1 | `57a38f09029a6687cb986a636403e2846283158864a2db53628750db97bc6885` | `b4d5f0471dc4b454c7466cebfa9ddb03fba506637b559b6fa9bd1fed4854cb64` |

Modules 43–45 have no standalone printed theorem: their tactic fragments are verified by module 46's final theorem.

## Exact theorem names and verbatim printed checks from successful Lake traces

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_01_GuardedObstacleSplit4D.lean:103:0: 'Poincare4DModern.Core.cdx24P2_exact_guarded_sweep_obstacle_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_02_GuardedParallelSweep4D.lean:121:0: 'Poincare4DModern.Core.cdx24P2_guardedParStep_of_separated_guard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_03_StrictNeckPath4D.lean:118:0: 'Poincare4DModern.Core.cdx24P2_strictNeck_path' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_03_StrictNeckPath4D.lean:119:0: 'Poincare4DModern.Core.cdx24P2_strictNeck_disj_extra' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_04_GuardedNeckMeridians4D.lean:127:0: 'Poincare4DModern.Core.cdx24P2_allCapBdy_sub_outCaps' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_04_GuardedNeckMeridians4D.lean:128:0: 'Poincare4DModern.Core.cdx24P2_strictNeck_disj_baseObs' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_04_GuardedNeckMeridians4D.lean:129:0: 'Poincare4DModern.Core.cdx24P2_guarded_strictNeck_meridian' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_05_LocalizedPushDown4D.lean:596:0: 'Poincare4DModern.Core.cdx24P2_localized_torus_pushdown' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_06_NeckAngularGate4D.lean:156:0: 'Poincare4DModern.Core.cdx24P2_neck516_iff_angular' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_06_NeckAngularGate4D.lean:157:0: 'Poincare4DModern.Core.cdx24P2_angular_to_strictChord' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_06_NeckAngularGate4D.lean:158:0: 'Poincare4DModern.Core.cdx24P2_neck_contact_margins' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_07_NeckOnlySweep4D.lean:393:0: 'Poincare4DModern.Core.cdx24P2_guarded_parTor_neckOnly' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_08_NeckGuardAudit4D.lean:89:0: 'Poincare4DModern.Core.cdx24P2_bodyClear_neckOnly' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_08_NeckGuardAudit4D.lean:90:0: 'Poincare4DModern.Core.cdx24P2_predeclared_guard_not_cover_exterior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_09_SelectedBodyResidualBridge4D.lean:96:0: 'Poincare4DModern.Core.cdx24P2_sub24_closedLoc_of_bodyResidualRepair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_09_SelectedBodyResidualBridge4D.lean:97:0: 'Poincare4DModern.Core.cdx24P2_hP1A_v3_of_bodyResidualRepair_sub25' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_10_PostGuardMeridian4D.lean:114:0: 'Poincare4DModern.Core.cdx24P2_strictNeck_disj_baseObs_postGuard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_10_PostGuardMeridian4D.lean:115:0: 'Poincare4DModern.Core.cdx24P2_guarded_strictNeck_meridian_postGuard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_11_PostGuardNeckSweep4D.lean:394:0: 'Poincare4DModern.Core.cdx24P2_postGuard_parTor_neckOnly' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_12_PostGuardBaseStep4D.lean:85:0: 'Poincare4DModern.Core.cdx24P2_hBase_step_of_postGuard' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_13_PostGuardExactAssembly4D.lean:153:0: 'Poincare4DModern.Core.cdx24P2_postGuard_not_predeclared' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_13_PostGuardExactAssembly4D.lean:154:0: 'Poincare4DModern.Core.cdx24P2_guardedParStep_of_postGuard' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_13_PostGuardExactAssembly4D.lean:155:0: 'Poincare4DModern.Core.cdx24P2_stepC_oracle_of_postGuard' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_13_PostGuardExactAssembly4D.lean:156:0: 'Poincare4DModern.Core.cdx24P2_exact_sep_of_postGuard' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_14_ActualExteriorGuard4D.lean:161:0: 'Poincare4DModern.Core.cdx24P2_exteriorDomain_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_14_ActualExteriorGuard4D.lean:162:0: 'Poincare4DModern.Core.cdx24P2_tor_sub_stage1' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_14_ActualExteriorGuard4D.lean:163:0: 'Poincare4DModern.Core.cdx24P2_ret_sub_stage1' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_14_ActualExteriorGuard4D.lean:164:0: 'Poincare4DModern.Core.cdx24P2_exteriorAt_sub_stage1' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_14_ActualExteriorGuard4D.lean:165:0: 'Poincare4DModern.Core.cdx24P2_exteriorUnion_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_14_ActualExteriorGuard4D.lean:166:0: 'Poincare4DModern.Core.cdx24P2_exteriorUnion_sub_shell' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_14_ActualExteriorGuard4D.lean:167:0: 'Poincare4DModern.Core.cdx24P2_retained_disj_exteriorUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_14_ActualExteriorGuard4D.lean:168:0: 'Poincare4DModern.Core.cdx24P2_localBall_disj_exteriorUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_14_ActualExteriorGuard4D.lean:169:0: 'Poincare4DModern.Core.cdx24P2_neck_disj_exteriorUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_14_ActualExteriorGuard4D.lean:170:0: 'Poincare4DModern.Core.cdx24P2_actualExterior_postGuard' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_15_MinimalFullTorGuard4D.lean:134:0: 'Poincare4DModern.Core.cdx24P2_allowedFullTorUnion_sub_shell' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_15_MinimalFullTorGuard4D.lean:135:0: 'Poincare4DModern.Core.cdx24P2_stage1Obs_union_guard' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_15_MinimalFullTorGuard4D.lean:136:0: 'Poincare4DModern.Core.cdx24P2_fullTorProtected_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_15_MinimalFullTorGuard4D.lean:137:0: 'Poincare4DModern.Core.cdx24P2_exposedFullTorClosure_sub_anyGuard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_15_MinimalFullTorGuard4D.lean:138:0: 'Poincare4DModern.Core.cdx24P2_exposedFullTorClosure_sub_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_15_MinimalFullTorGuard4D.lean:139:0: 'Poincare4DModern.Core.cdx24P2_exposedFullTorClosure_disj_interior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_15_MinimalFullTorGuard4D.lean:140:0: 'Poincare4DModern.Core.cdx24P2_minimalFullTorGuard_protected' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_15_MinimalFullTorGuard4D.lean:141:0: 'Poincare4DModern.Core.cdx24P2_exists_exact_postGuard_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_16_SelectedStaticGuardBridge4D.lean:95:0: 'Poincare4DModern.Core.cdx24P2_sub24_closedLoc_of_exposedContactForce' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_16_SelectedStaticGuardBridge4D.lean:96:0: 'Poincare4DModern.Core.cdx24P2_hP1A_v3_of_exposedContactForce_sub25' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_17_ExposedNormalFaces4D.lean:138:0: 'Poincare4DModern.Core.cdx24P2_exposed_retained_contact_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_17_ExposedNormalFaces4D.lean:139:0: 'Poincare4DModern.Core.cdx24P2_exposed_local_contact_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_17_ExposedNormalFaces4D.lean:140:0: 'Poincare4DModern.Core.cdx24P2_exposed_neck_contact_normal' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_17_ExposedNormalFaces4D.lean:141:0: 'Poincare4DModern.Core.cdx24P2_exposedContactsClear_iff_normalFaces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_18_ExactFrontierHandoff4D.lean:95:0: 'Poincare4DModern.Core.cdx24P2_exposedContactForce_of_normalFaceForce' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_18_ExactFrontierHandoff4D.lean:96:0: 'Poincare4DModern.Core.cdx24P2_sub24_closedLoc_of_exposedNormalFaceForce' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_18_ExactFrontierHandoff4D.lean:97:0: 'Poincare4DModern.Core.cdx24P2_hP1A_v3_of_exposedNormalFaceForce_sub25' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_18_ExactFrontierHandoff4D.lean:98:0: 'Poincare4DModern.Core.cdx24P2_actualExterior_guardedParStep' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_18_ExactFrontierHandoff4D.lean:99:0: 'Poincare4DModern.Core.cdx24P2_actualExterior_stepCOracle' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_19_MonotoneNeckPath4D.lean:99:0: 'Poincare4DModern.Core.cdx24P2_monotoneNeck_path' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_20_PrefixNeckMeridian4D.lean:87:0: 'Poincare4DModern.Core.cdx24P2_guarded_prefixNeck_meridian' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_21_PrefixContactMargins4D.lean:81:0: 'Poincare4DModern.Core.cdx24P2_prefix_contact_margins' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_22_PrefixNeckSweep4D.lean:411:0: 'Poincare4DModern.Core.cdx24P2_postGuard_parTor_prefix' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_23_PrefixCutoff4D.lean:165:0: 'Poincare4DModern.Core.cdx24P2_compact_prefix_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_23_PrefixCutoff4D.lean:166:0: 'Poincare4DModern.Core.cdx24P2_contactSpectrum_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_23_PrefixCutoff4D.lean:167:0: 'Poincare4DModern.Core.cdx24P2_narrowShell_parContact_neck516' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_23_PrefixCutoff4D.lean:168:0: 'Poincare4DModern.Core.cdx24P2_narrowShell_prefix_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_24_NarrowMonotoneNeckStep4D.lean:91:0: 'Poincare4DModern.Core.cdx24P2_narrowShell_monotone_neck_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_25_BaseMeridianSafePath4D.lean:538:0: 'Poincare4DModern.Core.cdx24P2_base_meridian_of_safe_path' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_26_SelectiveBaseThinning4D.lean:180:0: 'Poincare4DModern.Core.cdx24P2_exists_band_and_thin_avoids_on_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_26_SelectiveBaseThinning4D.lean:181:0: 'Poincare4DModern.Core.cdx24P2_narrowShell_sub_carrierUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_26_SelectiveBaseThinning4D.lean:182:0: 'Poincare4DModern.Core.cdx24P2_narrowShell_thinning_outside_bodyDisc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_27_SelectedThinningHandoff4D.lean:259:0: 'Poincare4DModern.Core.cdx24P2_stage1_exactClear_withBounds' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_27_SelectedThinningHandoff4D.lean:260:0: 'Poincare4DModern.Core.cdx24P2_stage1_closedLoc_withBounds' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_28_SelectedNarrowProjection4D.lean:102:0: 'Poincare4DModern.Core.cdx24P2_exists_selected_narrowProjection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_28_SelectedNarrowProjection4D.lean:103:0: 'Poincare4DModern.Core.cdx24P2_localBall_narrowClear_of_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_28_SelectedNarrowProjection4D.lean:104:0: 'Poincare4DModern.Core.cdx24P2_straightened_fibre_narrowClear_of_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_29_ProjectedNarrowPillarBridge4D.lean:169:0: 'Poincare4DModern.Core.cdx24P2_hP1A_v3_of_projectedNarrowStepC_sub25' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_30_SelectedCarrierPass1_4D.lean:195:0: 'Poincare4DModern.Core.cdx24P2_carrierUnion_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_30_SelectedCarrierPass1_4D.lean:196:0: 'Poincare4DModern.Core.cdx24P2_carrier_thinning_outside_bodyDisc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_30_SelectedCarrierPass1_4D.lean:197:0: 'Poincare4DModern.Core.cdx24P2_exists_selected_carrierProjection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_30_SelectedCarrierPass1_4D.lean:198:0: 'Poincare4DModern.Core.cdx24P2_carrierProjection_imp_narrow' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_30_SelectedCarrierPass1_4D.lean:199:0: 'Poincare4DModern.Core.cdx24P2_localBall_bodyClear_of_carrierProjection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_30_SelectedCarrierPass1_4D.lean:200:0: 'Poincare4DModern.Core.cdx24P2_pass1_rawFamily_of_carrierProjection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_31_PostPass1ExactBridge4D.lean:93:0: 'Poincare4DModern.Core.cdx24P2_narrowStepC_of_pass1_repair' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_32_ConvexNarrowProjection4D.lean:146:0: 'Poincare4DModern.Core.cdx24P2_quarterModel_norms' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_32_ConvexNarrowProjection4D.lean:147:0: 'Poincare4DModern.Core.cdx24P2_quarterModel_mem_closedBall4' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_32_ConvexNarrowProjection4D.lean:148:0: 'Poincare4DModern.Core.cdx24P2_narrowShell_quarterModel_mem_convexGuard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_32_ConvexNarrowProjection4D.lean:149:0: 'Poincare4DModern.Core.cdx24P2_convexQuarterGuard_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_32_ConvexNarrowProjection4D.lean:150:0: 'Poincare4DModern.Core.cdx24P2_convexQuarterGuard_convex' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_32_ConvexNarrowProjection4D.lean:151:0: 'Poincare4DModern.Core.cdx24P2_narrowShell_core_contact_in_convexGuard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_33_ConvexGuardExact4D.lean:73:0: 'Poincare4DModern.Core.cdx24P2_quarterGuard_mem_narrowShell' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_33_ConvexGuardExact4D.lean:74:0: 'Poincare4DModern.Core.cdx24P2_quarterGuard_iff_narrowShell' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_33_ConvexGuardExact4D.lean:75:0: 'Poincare4DModern.Core.cdx24P2_narrowShell_core_contact_iff_convexGuard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_34_FibreSeparationThinning4D.lean:126:0: 'Poincare4DModern.Core.cdx24P2_exists_thinning_separating_fibre_contacts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_35_SelectedConvexProtectedHandoff4D.lean:103:0: 'Poincare4DModern.Core.cdx24P2_exists_selected_convexProtectedHandoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_36_SelectedPass1ResidualPillar4D.lean:173:0: 'Poincare4DModern.Core.cdx24P2_hP1A_v3_of_carrierProjectedResidualRepair_sub25' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_37_PreSphereSelectedThinning4D.lean:115:0: 'Poincare4DModern.Core.cdx24P2_preSphere_maxPuncture_core_clear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_37_PreSphereSelectedThinning4D.lean:116:0: 'Poincare4DModern.Core.cdx24P2_preSphere_selected_base_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_38_ActualSphereGuardSelection4D.lean:195:0: 'Poincare4DModern.Core.cdx24P2_exists_sphereGuard_selection_of_preSpheres' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_38_ActualSphereGuardSelection4D.lean:196:0: 'Poincare4DModern.Core.cdx24P2_exists_actual_sphereGuard_selection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_39_PreSphereTailProtection4D.lean:137:0: 'Poincare4DModern.Core.cdx24P2_preSphereTail_closed_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_39_PreSphereTailProtection4D.lean:138:0: 'Poincare4DModern.Core.cdx24P2_preSphere_torus_contact_localized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_39_PreSphereTailProtection4D.lean:139:0: 'Poincare4DModern.Core.cdx24P2_exists_selected_sphere_tail_protection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_40_PreSphereAngularMargins4D.lean:109:0: 'Poincare4DModern.Core.cdx24P2_torus_seam_in_closedPuncture' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_40_PreSphereAngularMargins4D.lean:110:0: 'Poincare4DModern.Core.cdx24P2_preSphere_contact_angular_margins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_41_PreSphereGuideStrips4D.lean:141:0: 'Poincare4DModern.Core.cdx24P2_preSphere_core_contact_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_41_PreSphereGuideStrips4D.lean:142:0: 'Poincare4DModern.Core.cdx24P2_preSphere_native_endpoint_room' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_41_PreSphereGuideStrips4D.lean:143:0: 'Poincare4DModern.Core.cdx24P2_exists_preSphere_clearGuideStrips' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_42_ProtectedRawGuides4D.lean:116:0: 'Poincare4DModern.Core.SwarmV5.cdx24P2_build_single_glued_neck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_46_ProtectedRawSelection4D.lean:77:0: 'Poincare4DModern.Core.SwarmV5.cdx24P2_exists_stage1_excluded_hit_local_caps_raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_47_ProtectedExactDual4D.lean:157:0: 'Poincare4DModern.Core.SwarmV5.cdx24P2_exists_stage1_protected_exactDual_raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_48_ProtectedClosedLoc4D.lean:216:0: 'Poincare4DModern.Core.cdx24P2_stage1_exactClear_protected_withBounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_48_ProtectedClosedLoc4D.lean:217:0: 'Poincare4DModern.Core.cdx24P2_stage1_closedLoc_protected_withBounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_49_ProtectedSphereGuardSelection4D.lean:188:0: 'Poincare4DModern.Core.cdx24P2_exists_protected_sphereGuard_selection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_50_LocalPunctureOpenRoom4D.lean:77:0: 'Poincare4DModern.Core.cdx24P2_exists_localPuncture_open_room' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_51_ProtectedOpenLocalSelection4D.lean:65:0: 'Poincare4DModern.Core.cdx24P2_exists_protected_openLocal_selection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_52_ActualLocalBallClassification4D.lean:110:0: 'Poincare4DModern.Core.cdx24P2_exists_selected_localBall_classification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_53_BoundedTubeRadius4D.lean:551:0: 'Poincare4DModern.Core.SwarmV5.cdx24P2_build_single_bounded_neck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_54_GuardedBallDetour4D.lean:144:0: 'Poincare4DModern.Core.cdx24P2_joinedIn_remove_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_54_GuardedBallDetour4D.lean:145:0: 'Poincare4DModern.Core.cdx24P2_joinedIn_remove_finset_balls' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_55_ConvexGuardPuncturePartition4D.lean:111:0: 'Poincare4DModern.Core.cdx24P2_exists_convex_guard_puncture_caps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_56_ConvexGuardSafePaths4D.lean:101:0: 'Poincare4DModern.Core.cdx24P2_path_avoiding_partitioned_guard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_57_ActualPartitionedSafePaths4D.lean:190:0: 'Poincare4DModern.Core.cdx24P2_exists_selected_partitioned_safePaths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


## Sprint update (2026-12-08, selected local radial repair and compact guard)

**Status: Sub2.4 is not closed. Do not change the 22/24 cell count.**
The previous report's frontier-local-fill gap has been solved for the
actual selected Stage-1 construction (not arbitrary given S1).
The two independent new mathematical mechanisms are:

1. **Localized full-signature annular radial clearing (58–63).**
   Both signed normalized normal deviations and both Clifford angular
   directions are retained. At fixed radius the signature is injective;
   it is invariant under the exact radial push. Compactness provides a
   patch whose entire swept exterior lies in an arbitrarily small
   prescribed neighborhood of a carrier-frontier point. The carrier
   interior is separately preserved. Distinct geometric puncture
   centers receive disjoint open neighborhoods, allowing genuine
   double-point centers to coincide without assuming global Whitney
   injectivity. Carrier-center uniqueness is proved using
   `sub24Prot_no_real_dp_in_torusCarrier`.
   The selected finite puncture-width caps now realize the full
   exterior / covered interior / localized frontier trichotomy.
   `cdx24P2_pass1_rawFamily_localRadial` is the actual Pass-1 driver
   and `cdx24P2_exists_selected_radialPass1_safePaths` realizes its
   geometric classifier and all previously partitioned retained-base
   safe paths on ONE native protected selected Stage-1 handoff.

2. **Compact annular guard and actual Pass 0 (67–72).**
   The same full-signature patch construction works uniformly over an
   entire compact subset of the carrier frontier. The ambient
   `cdx24P2_exists_actual_narrowContact_room` selects an exterior
   guard for the actual narrow-shell Whitney core contact compactum,
   avoiding static body obstacles outside the own carrier, the
   chosen boundary obstacles, all actual preselected contraction
   spheres, foreign Whitney cores and all outer collars.
   `cdx24P2_exists_selected_compactGuardSpecs` makes these choices
   before Stage 1 and excludes every own puncture center outside
   the exact narrow-shell contact set. The new Pass-0 engine
   `cdx24P2_pass0_clear_all_compactGuards` clears the actual guard
   union within the strict 1/4 -> 27/100 budget while preserving body
   and neck slab and fixing the raw collar boundaries.

**Read-only dependency failure:** the attempted queued build of
`Cdx24P2_64_MonotoneStage1Band4D` terminated with exit 1 in
`Sub24Prot_02A_HalfwayGluedNeck4D` (a dependency maintained by
another lane). The latest dependency was being recompiled and did
not produce its required object. At that point 64–65 were not certified (superseded by the later successful retry below)
and were excluded from the interim compiled count. No read-only source was edited.
The independent native selected Pass-1 route does not require that
unbuilt dependency.

### Verified new files (source SHA256, line count)

- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_58_LocalRadialPatch4D.lean`: `21f97ed3269a9fadfadf40ad95faa5b2e7cd44c93a8ec83420791d041a7c62a8`, 232 lines.
- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_59_LocalRadialClear4D.lean`: `f8d9ce386d6f339ee30d297b348843acd9d82137d0a1558b912fc7fc5f64ffe2`, 325 lines.
- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_60_FrontierRadialRoom4D.lean`: `7a74811c0375e12600f1f3455dd4504df2a9d6ee128ae76b01e37be5ecac6feb`, 71 lines.
- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_61_SelectedRadialClassifier4D.lean`: `70ce13043574bcd01caf3f77b318b9bc126aed84184c3728174ab350f9edd5aa`, 182 lines.
- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_62_LocalRadialPass1_4D.lean`: `43da3947a700c3cb5af2a281b739345012c935ab67c5041047ab768500a408fb`, 508 lines.
- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_63_SelectedPass1SafePaths4D.lean`: `9d874b6d2a519bb42a823d3699027e847e524c94d47b880ae5d53cf43e1aa2b4`, 152 lines.
- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_67_CompactRadialGuard4D.lean`: `ec30980e0d1e3c8398ce4b730bffdaefff53d60fab7671f4291f998fe58f2035`, 163 lines.
- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_68_CompactRadialClear4D.lean`: `61d7e6fda29ed6e18bdc9ada45001badd96d13cdfa467f2ab0ffb89393f10497`, 325 lines.
- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_69_ActualCompactGuardRooms4D.lean`: `68264920522ec04d66ef62ff5940f528587e953c9d0fa06da428ea4a5bee8fbb`, 178 lines.
- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_70_CompactGuardSpec4D.lean`: `f7f76a08080d28aba4902340348e818b51e15b90745b5c095ce370fca53992dc`, 87 lines.
- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_71_SelectedCompactGuardSpec4D.lean`: `e4be8fb77459c1955e27edad80bcf5030a3174e957d73071f816a4b32be12851`, 84 lines.
- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_72_CompactGuardPass0_4D.lean`: `94ee73c043fa0d6c55829fd1e16e08d7d1a19a71820194a4c1bcbfb74071bead`, 213 lines.


Queued builds:
- 58: exit 0 (4269 jobs).
- 63 (including 59–62): exit 0 (4378 jobs); zero owned target warnings.
- 67: exit 0 (4270 jobs).
- 72 (including 68–71): exit 0 (4334 jobs); zero owned target warnings.
All source files listed above have fewer than 600 lines and no banned
tokens (whole-token check). No unconditional exact separation or
joint readiness claim follows yet.

### Verbatim new axiom-print evidence

```
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_58_LocalRadialPatch4D.lean:225:0: 'Poincare4DModern.Core.cdx24P2_raySignature_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_58_LocalRadialPatch4D.lean:226:0: 'Poincare4DModern.Core.cdx24P2_raySignature_push' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_58_LocalRadialPatch4D.lean:227:0: 'Poincare4DModern.Core.cdx24P2_raySignature_radius_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_58_LocalRadialPatch4D.lean:228:0: 'Poincare4DModern.Core.cdx24P2_radialPatch_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_58_LocalRadialPatch4D.lean:229:0: 'Poincare4DModern.Core.cdx24P2_radialPatch_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_58_LocalRadialPatch4D.lean:230:0: 'Poincare4DModern.Core.cdx24P2_radialPatch_push' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_58_LocalRadialPatch4D.lean:231:0: 'Poincare4DModern.Core.cdx24P2_exists_local_radialPatch' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_59_LocalRadialClear4D.lean:324:0: 'Poincare4DModern.Core.cdx24P2_cliffRadPush_clear_localPatch_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_60_FrontierRadialRoom4D.lean:70:0: 'Poincare4DModern.Core.cdx24P2_exists_frontier_radialRoom' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_61_SelectedRadialClassifier4D.lean:179:0: 'Poincare4DModern.Core.cdx24P2_puncCenter_unique_in_carrier' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_61_SelectedRadialClassifier4D.lean:180:0: 'Poincare4DModern.Core.cdx24P2_exists_puncCenter_rooms' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_61_SelectedRadialClassifier4D.lean:181:0: 'Poincare4DModern.Core.cdx24P2_exists_radialClassifier_rooms' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_62_LocalRadialPass1_4D.lean:507:0: 'Poincare4DModern.Core.cdx24P2_pass1_clear_localRadial' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_63_SelectedPass1SafePaths4D.lean:150:0: 'Poincare4DModern.Core.cdx24P2_pass1_rawFamily_localRadial' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_63_SelectedPass1SafePaths4D.lean:151:0: 'Poincare4DModern.Core.cdx24P2_exists_selected_radialPass1_safePaths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_67_CompactRadialGuard4D.lean:159:0: 'Poincare4DModern.Core.cdx24P2_radialSetPatch_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_67_CompactRadialGuard4D.lean:160:0: 'Poincare4DModern.Core.cdx24P2_radialSetPatch_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_67_CompactRadialGuard4D.lean:161:0: 'Poincare4DModern.Core.cdx24P2_radialSetPatch_push' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_67_CompactRadialGuard4D.lean:162:0: 'Poincare4DModern.Core.cdx24P2_exists_compact_radialGuard' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_68_CompactRadialClear4D.lean:324:0: 'Poincare4DModern.Core.cdx24P2_cliffRadPush_clear_compactGuard_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_69_ActualCompactGuardRooms4D.lean:176:0: 'Poincare4DModern.Core.cdx24P2_exists_compact_carrierRoom' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_69_ActualCompactGuardRooms4D.lean:177:0: 'Poincare4DModern.Core.cdx24P2_exists_actual_narrowContact_room' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_70_CompactGuardSpec4D.lean:85:0: 'Poincare4DModern.Core.Cdx24P2CompactGuardSpec.B_box_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_70_CompactGuardSpec4D.lean:86:0: 'Poincare4DModern.Core.cdx24P2_guardUnion_isClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_71_SelectedCompactGuardSpec4D.lean:83:0: 'Poincare4DModern.Core.cdx24P2_exists_selected_compactGuardSpecs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_72_CompactGuardPass0_4D.lean:212:0: 'Poincare4DModern.Core.cdx24P2_pass0_clear_all_compactGuards' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### Additional verified native witnesses and guard-preserving Pass 1 (66, 73–75)

- **66: `cdx24P2_exists_actual_selectedPass1`**: actual top-down
  construction from the prepared Stage-3 input and outward caps/probe,
  using preselected spheres, native slab-fill pairing, the SAME selected
  native ClosedLoc S1, actual Stage 0, actual Step B, and the complete
  Pass-1 raw family. Also returns its safe retained-base paths and
  sphere-fibre clearance. No remaining Pass-1 geometric selector is
  assumed. The large record formulation was replaced by an existential
  result after proving too costly to elaborate; the final build is
  successful.
- **73–74:** `cdx24P2_exists_guardRadialClassifier_rooms` proves the
  actual local-fill classifier preserving all compact guards already
  cleared by Pass 0. It handles contact centers contained in their
  guard, interior carrier centers, exterior centers, and genuine
  frontier centers outside the guard. The latter have compact local
  radial sweeps avoiding the whole guard union.
  `cdx24P2_pass1_preserve_compactGuards` is the complete local-label
  sweep with the preserved guards and strict 27/100 → 3/10 budget.
- **75:** `cdx24P2_exists_convex_guard_puncture_caps_in_open` fits the
  enlarged convex parameter guard into any preselected open room and
  partitions all punctures with positive radius caps.
  `cdx24P2_exists_compact_guard_normalCap` fits the entire compact
  guard fibre with normal radius 2 into the target open room.

- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_66_ActualSelectedPass1Witness4D.lean`: `df9e0e93a3609e6dcd9d5af9f27e4da94997be86ccfeea43446da30921328ace`, 130 lines.
- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_73_CompactGuardPass1Rooms4D.lean`: `d02d573551350ebb7472ce25392a32d7554bad137490f94c84d7360858254714`, 129 lines.
- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_74_CompactGuardPreservingPass1_4D.lean`: `83ac2a280f6b2ff33654e892f00e3319b1af74ace43ae40ea98b233f38d1f0f4`, 519 lines.
- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_75_GuardPartitionNormalRoom4D.lean`: `6466750dcbf6117f5e91a54b6cbd71c1dad3fd236f6fef0b942bd6343571d83c`, 153 lines.


Successful queued 66 build: exit 0 (4379 jobs). Successful queued
74 build: exit 0 (4336 jobs). 75 independently elaborated cleanly as
a dependency in the subsequent 77 target traversal; the first 76
attempt failed on a set-image inclusion (not in 75).

```
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_66_ActualSelectedPass1Witness4D.lean:129:0: 'Poincare4DModern.Core.cdx24P2_exists_actual_selectedPass1' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_73_CompactGuardPass1Rooms4D.lean:128:0: 'Poincare4DModern.Core.cdx24P2_exists_guardRadialClassifier_rooms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_74_CompactGuardPreservingPass1_4D.lean:518:0: 'Poincare4DModern.Core.cdx24P2_pass1_preserve_compactGuards' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_75_GuardPartitionNormalRoom4D.lean:151:0: 'Poincare4DModern.Core.cdx24P2_exists_convex_guard_puncture_caps_in_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_75_GuardPartitionNormalRoom4D.lean:152:0: 'Poincare4DModern.Core.cdx24P2_exists_compact_guard_normalCap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


### Selected compact-guard handoff and actual Pass-01 family engine (76–77, 79)

- **76** `cdx24P2_exists_selected_compactGuard_handoff` now realizes
  ALL compact-guard and local-fill room caps on one actual native
  ClosedLoc handoff, including caps for BOTH local-fill and tubed
  puncture radii. All closed guard fibres through normal radius 2
  lie in the carrier or its compact radial patch and miss every
  preselected contraction sphere. Every base avoids all foreign
  swept guard envelopes. The guard is compact with the original
  puncture partition, narrow-shell projection and safe paths.
  The preselected contraction spheres are upgraded to actual
  Round-1 sphere objects at the same S1.
- **77** `cdx24P2_pass01_rawFamily_preserve_compactGuards` runs
  Passes 0 and 1 on every actual Step-B raw collar, preserving
  the complete selected guard union, closed local-fill balls
  and body/neck slab within the strict 3/10 budget.
- **79** `cdx24P2_postPass01_guard_contact_margin` proves a
  positive open tangential neighborhood of the whole compact
  parameter guard and a positive extended-normal margin, uniform
  over the actual compact collar image. Thus no post-Pass01 map
  can meet a retained fibre over the guard or these margins, including
  both normal faces. This supplies the contact-avoidance part of the
  Pass-2A setup without another radial sweep at fixed S1.

- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_76_SelectedCompactGuardHandoff4D.lean`: `c3832a14f8f3f2b74ebaccc0fd7a8fea3632e95c0a71de2aca9d88266dd9258c`, 278 lines.
- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_77_CompactGuardPass01Family4D.lean`: `46265791fc59419a7a76e2065caa4dc56fa84478d1abe1154f61894789f15d39`, 76 lines.
- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_79_PostPass01ContactMargins4D.lean`: `0f18d21684e856ca127a45fbbb3f2f5e3a820c1ed732300067dfd6a82119e110`, 86 lines.


Queued 77 build exit 0 (4389 jobs); 79 build exit 0 (4337 jobs).
Zero owned target warnings.

```
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_76_SelectedCompactGuardHandoff4D.lean:277:0: 'Poincare4DModern.Core.cdx24P2_exists_selected_compactGuard_handoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_77_CompactGuardPass01Family4D.lean:75:0: 'Poincare4DModern.Core.cdx24P2_pass01_rawFamily_preserve_compactGuards' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_79_PostPass01ContactMargins4D.lean:84:0: 'Poincare4DModern.Core.cdx24P2_stage1_base_product_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_79_PostPass01ContactMargins4D.lean:85:0: 'Poincare4DModern.Core.cdx24P2_postPass01_guard_contact_margin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


### Actual protected Pass-01 raw B-hit witness (78)

**Verified theorem** `cdx24P2_exists_actual_selectedPass01` is the
unconditional top-down selected witness construction relative to the
prepared Stage-3 extra. It chooses actual pre-spheres and native slab
pairings, selects S1 with the complete compact guard of 76, constructs
the genuine C0 and B by the existing Stage-0/Step-B engines, executes
77, and returns the exact f-family plus the contact margin of 79
for EVERY raw collar and EVERY retained label. It retains the selected
S1, sphere family, narrow projection, safe paths, foreign guard
clearance, actual closed slab set, and literal raw collar boundary data.
This is not an assumed post-Pass-1 repair leaf.

- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_78_ActualSelectedPass01Witness4D.lean`: `9a37b02a78155b0e9e87fbf101d37944b61257d394aa6f25ba5ebec4bafe9ac8`, 151 lines.


Queued build exit 0, 4391 jobs, zero owned target warnings.

```
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_78_ActualSelectedPass01Witness4D.lean:150:0: 'Poincare4DModern.Core.cdx24P2_exists_actual_selectedPass01' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The actual Pass-01 gap is thus closed on this selected native route.
This does NOT close the literal universal ClosedLoc Step-C leaf, and
does NOT furnish a full sep or the joint Sub2.5 Ready condition.

### Exact-neck thinning, persistent retained guard and strict meridian caps (80–83)

* **80**: the exact neck-and-slab set misses the raw collar; the
  central quarter point belongs to the narrow shell; simultaneous
  selected thinning removes exact-neck/slab contacts outside the
  selected compact parameter guard.
* **81**: the actual retained-base portion over that guard is compact
  and its union is closed; it avoids every contraction sphere and
  is contained in the Pass-01 obstacles. Foreign retained fibres
  avoid the persistent guard by the separated neighbourhoods and
  same-chart injection.
* **82**: native top-down exact-neck guard selection, simultaneously
  retaining the guard/sphere, narrow-shell, exact-neck/slab and
  strict safe path data.
* **83**: strict retained-base fibre avoidance against narrow static
  obstacles and local fills, and a continuous meridian cap along
  the actual safe path, disjoint from the full current obstacles
  and other protected retained blocks.

- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_80_ExactNeckProjection4D.lean`: `f101cc1bba184ed4bd982afe7d9736aadc50b8f6e6ff90f1a5fc0479dadc5ed0`, 92 lines.
- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_81_RetainedGuardObstacle4D.lean`: `7bbd2adf689d227375a97053bb1998e570979abad8ec6e81c9354533c362ac1b`, 117 lines.
- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_82_SelectedExactNeckGuard4D.lean`: `5c9992c0d7e3d68b755d864b6a74037eb2f356014858c4874a9eec8a97616fef`, 289 lines.
- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_83_ActualGuardMeridianCaps4D.lean`: `b092c323f4d7dd6870b6b7a2883966db328e74ba6ffe1d8a537ead58e9923032`, 191 lines.

Queued 82 build exit 0 (4390 jobs); queued 83 build exit 0
(4386 jobs). Zero owned target warnings.

```
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_80_ExactNeckProjection4D.lean:89:0: 'Poincare4DModern.Core.cdx24P2_exactNeckAndSlab_disj_collar' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_80_ExactNeckProjection4D.lean:90:0: 'Poincare4DModern.Core.cdx24P2_q_mem_narrowShell' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_80_ExactNeckProjection4D.lean:91:0: 'Poincare4DModern.Core.cdx24P2_exists_narrow_exact_thinning' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_82_SelectedExactNeckGuard4D.lean:288:0: 'Poincare4DModern.Core.cdx24P2_exists_selected_exactNeckGuard_handoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_81_RetainedGuardObstacle4D.lean:113:0: 'Poincare4DModern.Core.cdx24P2_retainedGuard_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_81_RetainedGuardObstacle4D.lean:114:0: 'Poincare4DModern.Core.cdx24P2_retainedGuardUnion_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_81_RetainedGuardObstacle4D.lean:115:0: 'Poincare4DModern.Core.cdx24P2_retainedGuard_fibre_avoid' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_81_RetainedGuardObstacle4D.lean:116:0: 'Poincare4DModern.Core.cdx24P2_retainedGuardUnion_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_83_ActualGuardMeridianCaps4D.lean:188:0: 'Poincare4DModern.Core.cdx24P2_retainedFibre_clear_narrowStatic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_83_ActualGuardMeridianCaps4D.lean:189:0: 'Poincare4DModern.Core.cdx24P2_retainedFibre_clear_localFill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_83_ActualGuardMeridianCaps4D.lean:190:0: 'Poincare4DModern.Core.cdx24P2_guarded_meridian_cap_of_selected_path' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### Previously blocked native monotone-neck selection — verified retry (64–65)

The read-only halfway-neck dependency eventually compiled in its
own lane. The queued retry recovered both 64 and 65: these are now
verified and supersede the earlier dependency-blocked status.
The full native monotone Stage-1 builder preserves arbitrary
preselected thinning bands and all requested puncture radius caps.
The selected monotone radial classifier then runs on that same S1.

- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_64_MonotoneStage1Band4D.lean`: `097e035220c14e553e881a137c5db7f45f6479a8f2e48d3a79e6c4511065a0f4`, 488 lines.
- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_65_SelectedMonotoneRadial4D.lean`: `3a543da3109c611d604749995d68a5b10202c4d7e798cd54399ef64606f79072`, 212 lines.

Queued 65 build exit 0 (4385 jobs), zero owned target warnings.

```
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_64_MonotoneStage1Band4D.lean:485:0: 'Poincare4DModern.Core.cdx24P2_stage1_exactClear_monotone_withBand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_64_MonotoneStage1Band4D.lean:486:0: 'Poincare4DModern.Core.cdx24P2_exists_monotone_stage1_withBand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_65_SelectedMonotoneRadial4D.lean:211:0: 'Poincare4DModern.Core.cdx24P2_exists_selected_monotone_radialPass1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Build completed successfully (4385 jobs).
```

### Further compiled selected ingredients (84–86, 88–89, 91)

* **84** realizes the actual selected Pass-01 family and strict meridian caps
  on one and the same S1, with the exact-neck projection and closed guard
  partition. **85** gives the seam-fringe meridian caps for arbitrary compact
  selected guard data, independent of a legacy radial-box guard.
* **86** selects all positive Pass-2A geometric margins from the actual
  compact guard contact margin, excluding only puncture disks disjoint
  from the guard. Complete guard image compactness and both collar
  avoidance statements are proved.
* **88** exposes the actual guard-free paths (not merely their images'
  shell avoidance), compact guard size, and hit-point exclusion.
* **89** treats local-fill seams separately from parallel seams, and
  recovers a new positive full-normal relative guard contact margin
  after each previous label sweep.
* **91** combines the compact guard construction with the native
  halfway-monotone Stage-1 selection of 64. The construction also
  excludes all actual parallel puncture disks from the convex guard
  and constructs the exact Sub24TrimConvexBaseGuard for Pass 2B,
  relative to the literal outer narrow shell. This uses the same
  selected Stage-1 handoff, not a later rechoice of S1.

- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_84_SelectedStrictMeridiansWitness4D.lean`: `475ac1de7760fdc4f1e5c02f7ca91d295d5b9d702e1f02b850b0e0bb9ca3c024`, 200 lines.
- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_85_SelectedSeamFringeMeridians4D.lean`: `9822abb783439617d7021cffbc9a602f110d72a392879cedefe726e16b24c304`, 289 lines.
- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_86_SelectedPass2AGuardSetup4D.lean`: `4546e8675ab63d12c2e7bd2f34dc7b66d9a94c4664aa7bd3d9a03a24948c207c`, 278 lines.
- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_88_SelectedGuardPaths4D.lean`: `741ad7e5e85124d575145674c88629d0e2272d42e7876db994fef48351528111`, 292 lines.
- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_89_PersistentGuardMargin4D.lean`: `86874e674c7979f14718a00846e6e6159d5efcbdc9d05a731da7826fe429153f`, 116 lines.
- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_91_SelectedMonotoneGuardPaths4D.lean`: `64dbcbbf65e7b96ff67aefcc8800201dedc911a72a8de8280313c7695ca56da5`, 347 lines.

The following declarations individually compiled with no owned warnings
and generated their target objects in the queued composite builds.
A later dependent module (87) still failed in that composite build;
therefore no aggregate closure is claimed from this evidence alone.

```
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_85_SelectedSeamFringeMeridians4D.lean:288:0: 'Poincare4DModern.Core.cdx24P2_meridian_caps_on_Aext_selected_guard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_89_PersistentGuardMargin4D.lean:114:0: 'Poincare4DModern.Core.cdx24P2_retainedFibre_clear_localFill_of_local_strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_89_PersistentGuardMargin4D.lean:115:0: 'Poincare4DModern.Core.cdx24P2_retained_guard_contact_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_88_SelectedGuardPaths4D.lean:291:0: 'Poincare4DModern.Core.cdx24P2_exists_selected_guardPaths_handoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_84_SelectedStrictMeridiansWitness4D.lean:199:0: 'Poincare4DModern.Core.cdx24P2_exists_actual_Pass01_strictMeridians' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_91_SelectedMonotoneGuardPaths4D.lean:346:0: 'Poincare4DModern.Core.cdx24P2_exists_monotone_guardPaths_handoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_86_SelectedPass2AGuardSetup4D.lean:276:0: 'Poincare4DModern.Core.cdx24P2_pass2A_selected_guard_setup' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Complete selected Pass 2A clearing (87, 90) — kernel verified

The one-label theorem now runs the actual transverse push-down using
the selected compact guard and fringe meridians, with no post-hoc
radial-box preclear. The finite sweep then protects all previously
cleared retained labels and the actual persistent retained guard.
The far parts of all unfinished retained labels stay untouched,
so every new hit is inside the strict 3/10 shell and the next
single-label repair fits inside the 7/20 shell. This clears every
retained base while preserving the exact static narrow-shell and
closed local-fill obstacles.

- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_87_SelectedPass2AOneLabel4D.lean`: `b08f1b8bfab9e4dec97da30e061fbfa9040782e926bea057844f2cc0f33a4539`, 532 lines.
- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_90_SelectedPass2ASweep4D.lean`: `fb3263f05b30e837c7311eacebf652e56cb8b7bfdf74eacdcfba922fd249393a`, 246 lines.

Both modules were built and had zero owned warnings on the latest
queued composite run; the dependent 92 assembly had two errors
(which have been addressed for the next queued run).

```
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_87_SelectedPass2AOneLabel4D.lean:530:0: 'Poincare4DModern.Core.cdx24P2_pass2A_selected_one_label' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_90_SelectedPass2ASweep4D.lean:245:0: 'Poincare4DModern.Core.cdx24P2_pass2A_selected_sweep' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Independent project-level selected-witness closure (read-only sibling evidence)

A separate lane's completed report
`coord_lead/W2/P1A/CLI_F3_SUB24_TRIM_RESTORE_DONE.md` records
queued exit 0 (4574 jobs), zero target warnings and the standard
three axioms for
`sub24Trim_exists_stage1_and_sep_uncond :
  Sub24TrimExistentialWitnessClosure Sub24ProtStage3ExtraPred`
and `sub24Trim_hP1A_v3_of_sub25` plus the V15 bridges.
The corresponding source and object files are present.
This independently eliminates Sub2.4 on the **constructed-witness
route** into the frozen hP1A_v3, using the earlier Cdx24P2 radial
classifier/Pass-1 work. It does not establish the universal arbitrary-S1
post-hoc restore. No sibling file has been edited; this evidence is
credited to the sibling lane, not claimed as an own-prefix compilation.

- `BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_04D2_UncondClosure4D.lean` (read-only): source SHA256 `5cf66e12327987de1a49a3a94b396139d671d4f24b6d8d2b15441a8d143cd30e`; object SHA256 `a77e152f68b7d7160920341e5910be1d2436cad0eea3a77da6d855e9022f2842`.
- `BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_CloseRestore4D.lean` (read-only): source SHA256 `67145eee773da793a51f8b8fd0b98dba4d747c666ffd4936e9e5f72ae1ae45b9`; object SHA256 `6a15aa80090a1980a4e6a1c28b76e9b9db58e31fb79e0b46ba225ee64119a43f`.

The read-only report gives the following verbatim axiom output:

```
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_04D2_UncondClosure4D.lean:264:0: 'Poincare4DModern.Core.sub24Trim_exists_stage1_and_sep_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_CloseRestore4D.lean:71:0: 'Poincare4DModern.Core.sub24Trim_exists_stage1_and_sep_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_CloseRestore4D.lean:72:0: 'Poincare4DModern.Core.sub24Trim_hP1A_v3_of_sub25' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_CloseRestore4D.lean:73:0: 'Poincare4DModern.Core.sub24Trim_hP1A_v3_of_v15_sub25_two' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_CloseRestore4D.lean:74:0: 'Poincare4DModern.Core.sub24Trim_hP1A_v3_of_v15_sub25_three' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Own-lane final assembly awaiting the mandatory build slot (interim snapshot)

The complete selected exact assembly (92), direct frozen bridges (93)
and dependency walks (94) have been written. The latest completed
composite build passed 87 and 90 with zero warnings; it stopped on
92's two interface issues, both corrected in source. The retry is
waiting in the mandatory shared-slot queue; no final own-prefix
certificate is claimed until it exits successfully.

- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_92_SelectedExactSepClosure4D.lean` (pending): `95428023abf3b885d65cc15e1a1e1d0416a1f28bb9c8cf7dc15e7967f012a913`, 199 lines.
- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_93_SelectedSepFrozenBridge4D.lean` (pending): `aa1b14454ba52a123d0c15dda360cb0fdbde8afbb8a05559dd7f06c579a34cd6`, 30 lines.
- `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_94_SelectedSepRootAudit4D.lean` (pending): `8fccef19cefc08471597a575a69c756f7f09f0ec75eb9b11e9471ddc207d9c4d`, 102 lines.


## Current full owned-file manifest (source and object hashes)
At the recorded timestamp: 94 source files, maximum line count 597, banned-token or line-limit violations 0, missing object files 3, stale objects 0. Source hashes are for the current files; absence of an object is explicitly marked pending.

| Source file | Lines | Source SHA256 | Object SHA256 |
|---|---:|---|---|
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_01_GuardedObstacleSplit4D.lean` | 104 | `92ed43f20ac7ca0d8069d1067d382fe5b026eba828c89792641e0ccf18cc9b65` | `68cceaf397cc6bfb4099bcf13bf5c60643be64642f1809daf3535f75a9877646` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_02_GuardedParallelSweep4D.lean` | 122 | `7055ce2e0bcf1be634a703cfde05669547dbadf47fbbfeef06922ae2aeb66ab8` | `c9b8544a1396377d9e07447103cae5f5689ac0bb8b681a340a02557fbbd4d70b` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_03_StrictNeckPath4D.lean` | 120 | `7f9edc4a15b8ec150a695d6534f8547b561efe57cea34ebc3eadc53665f46aa8` | `c6c5b754669a888610e630ede6ef501e53cebe6ffc00df8d9e6fe9446757abff` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_04_GuardedNeckMeridians4D.lean` | 130 | `eb25e26fbe11046b973a17aa307596107fcb30a5fb7005462be508969e978ee0` | `ac4602d895a67d0ccb53277e9fa5773b6ce3190282cda74be4686aec65488665` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_05_LocalizedPushDown4D.lean` | 597 | `538500f65bae572cd2c005ae1cd72fd63cca03f9703e303684501106a1db4b2f` | `42a92d4f79f354858983c8b170ee954e56883cb9211e0897080433de564adb5f` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_06_NeckAngularGate4D.lean` | 159 | `18c52ece5a47e50a6700a89f7a6cd6d59ea4737dc0fcc8e318a312db006b2fcc` | `bcd9e575fd0e6e363ea0238ccf4d82dcd2e5e1af676ce875d984c6ca156961bf` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_07_NeckOnlySweep4D.lean` | 394 | `3ab01f3ce64a5c518cfbe3598f8422a74353bad4cda475b6fb74d65fb8e5da09` | `e74aca15dda6c23af4c437221caebdaee722259af000bd05e813f1420fe1632f` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_08_NeckGuardAudit4D.lean` | 91 | `7afe8ede7e2e958a6e107efbd94a82dc425242f5c66c80ed43fb863967d2846a` | `103d53a1785021d1e9b539c24a6892f5a6efcbc34aba6ef4051203c8e0bd1944` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_09_SelectedBodyResidualBridge4D.lean` | 98 | `6b1e35bbc3efdb9a65464126c5a0a0be890fbcf32a0fe97078e2801823ecf4a5` | `082ba2cf835eddd100a54a2810c2a2c2f66514fa46e693ff31722b6ad3d5ae42` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_10_PostGuardMeridian4D.lean` | 116 | `1332d9f71ef9c0f6d8258e560e83d2a806596780b03794f80cb3d48084badf67` | `1eaea0cafa29b7e75aa39eb79ed0b74b1e968ea2153922830abbea2228d445ac` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_11_PostGuardNeckSweep4D.lean` | 395 | `c5c268bf6eb1b1a7f35fa25b9d3cd3f02809d2f6b33753730723ed981019405e` | `d09a095586d28638f6a8df8a6937e72caaaefc691c895df8fc817dfd76798f63` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_12_PostGuardBaseStep4D.lean` | 86 | `23c83ae4079e0100e4bd688015cca99f1ed59cb35a715761c5c139710773d7ee` | `6a43065c1d48a10e3ad4556976128dd8eee5efdc31208e1be12a56baf3505c17` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_13_PostGuardExactAssembly4D.lean` | 157 | `b21cae821ca446ca8b38f49421452e14e349b5ebdf6ed1a428d92e558bbb7559` | `f32bb747f8589066a177da10e0a3b1bd241472cdbb3634eca23fd8158b3d9531` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_14_ActualExteriorGuard4D.lean` | 171 | `4d10837d2ae7c5926ad670c40fb15104923164bc99ca501e677b663efa49a8e1` | `5eedbc1b51fd6a602cbefce7da98d37ed51d0d896042356cff0d6e3a73118749` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_15_MinimalFullTorGuard4D.lean` | 142 | `bd96c7eb67b2d31f934ff4f340eae89c18d64dd38ff614563088235c9681e508` | `2580b70267c4877b405a2733709edc54880ecdd8af676912f1cf08a8cf444114` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_16_SelectedStaticGuardBridge4D.lean` | 97 | `bcdb943538dfe3971b1137f4d271a09a10a445d9c3ec22c3abae47ae92b589a2` | `af70fa4c461e947961038da6d68ae54686dc0d43451925f45c4e1ec128c84194` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_17_ExposedNormalFaces4D.lean` | 142 | `5e68ab2d0d8b2b6c7335f49faa7081945ee938c3995948b735a06994123d0113` | `2a0c78fdb8df9be12ae704f6f8da6005131c3f36708094e6e8496907adefa12f` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_18_ExactFrontierHandoff4D.lean` | 100 | `05f25fceaf7b6b7ea460cfb4ca1fef829e547649729b989f733c66fb4e9d5e0d` | `666b7124f4d4775ece4f120ac0cc13bce217bbdcbaff998b4974ee6261e73a06` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_19_MonotoneNeckPath4D.lean` | 100 | `cadf0cb47da621f12cb1a7e80262287260db44bded7b1143796dd184476b9463` | `32c168190e5df33b92d9e98afe35fde74d58cd606bb374b393ec349a988ae84e` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_20_PrefixNeckMeridian4D.lean` | 88 | `3c57b98d9603a77ddba5037c26b163f28f9ae7597fe103e325f3dff6d90f9f42` | `77308f54f08b731fdb32f0294141705a48e05ce2fb4140f68b0fbd860780848d` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_21_PrefixContactMargins4D.lean` | 82 | `8a60d0d01811d2360673e322362a13cea49c317b91d19290f96fd8be851c276d` | `919f8d2bfcc877048c8c711c6352d8b8f687c6153612f7cf4c7ed5ecb6df2c13` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_22_PrefixNeckSweep4D.lean` | 412 | `467615ab2621995a5dcac95e9fcc35f06cdcff4f27c179f728b032238289eb31` | `e3cc373aa7fd874243943937d862b45c23335110dff6b321d386a7f5ced2ff06` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_23_PrefixCutoff4D.lean` | 169 | `917aa33de411b702731f3f3589a0b24848a9803f881f03e24734f5d8474198fc` | `997956413ce7348bf61f1c862abfe981d34e0f0ab160c69d92c1931ddde6b483` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_24_NarrowMonotoneNeckStep4D.lean` | 92 | `7d506d01bc5270b9166f0104245ec2632fc4b2d88ce7606a388050cb5952fd0b` | `5f89a518ce2ea0326d340f69594c16df8f6685696665aafb784dbbeceacbe381` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_25_BaseMeridianSafePath4D.lean` | 539 | `4b5c37c0b64cb25c24d9b328ee4ea02c360f2f9b22cc339bd6554df7b1e933fa` | `e016b587f9715a94e67ae2c1d4f9bd1daf39c49d8df858aad5a745ae09665569` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_26_SelectiveBaseThinning4D.lean` | 183 | `4693866e545a431f29a61008be27143ce6209975c6514cfe7045c21626b77b95` | `c0c2f4f5a5ede42e7bf7e24a312ab6d07343e55623085e60121c0ac8f14223d6` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_27_SelectedThinningHandoff4D.lean` | 261 | `c1a9464568f3d75a43932459d25b8264dfc6d7eec2ae6ea8da4d98fc6c416b76` | `2ce4318d9ec91b36bedfa464878e04e38e398301596acbd2c5bb502a01526df3` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_28_SelectedNarrowProjection4D.lean` | 105 | `0c6d53583d6368b449081821d9fde524d42f1309b59a455abf2e013b6fe154de` | `eafb9e9a8fb481ef8084ff0c3edcbe27b86fae0f3548b6f4d41173b08c890b4d` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_29_ProjectedNarrowPillarBridge4D.lean` | 170 | `9eaa432e00d9817032ba5f038ef7b2a39720bf3477352041935f81ad457ce8d0` | `abfd03a31e4c1c2e3f42d193aa296e67ce677cdb892ec72b97f9af9b3c2643a8` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_30_SelectedCarrierPass1_4D.lean` | 201 | `b8e2cd56b6d7f31f72919480a14d13117f5afa9557b163c9359ca6004a1cd2cb` | `b1093344c1d34f59fb08cdcd3ab916f940eea16fa013cbd293ff94a7f65335ea` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_31_PostPass1ExactBridge4D.lean` | 94 | `68c9050666f7d7f1a94d6b63a97c1e356a0108c1d5c4b336c744f2d074332f11` | `278ccfffb29d68a9b720eda070157639e908e7205b42e93d43359d1fa42a457d` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_32_ConvexNarrowProjection4D.lean` | 152 | `08211cd0468b7bdfd28d68dd53d66add1e52914bead0b732bbd49e6653587938` | `f63946300899090a483bcfe5335505cce87101f7a6d4a84202068ae8f317a454` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_33_ConvexGuardExact4D.lean` | 76 | `dda9a34a4054d0188d92ae436cedfe6a78cdd050310707720462940428121481` | `5cb9f91742822ed16cec7b26545ebb81b35e196fd86514de7dc7a82e58ef541b` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_34_FibreSeparationThinning4D.lean` | 127 | `8c6a4ca6ee179519b7ee38755402570dfbe4be0c11f17bf2e387f6ad4e0c73c6` | `41d97e5aa9195940914bf4a6af129b4e303274948470e75c2eb7258e1864cfae` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_35_SelectedConvexProtectedHandoff4D.lean` | 104 | `21e5a92f8d3a25e0fa63accd9e152d65c519254afd6e743196cc5374a74c95f1` | `d8cd203baa91a6abd11236f6b9ddf4e328a11defbf2f030f0330b37151109303` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_36_SelectedPass1ResidualPillar4D.lean` | 174 | `f3fa333db4c0daf6c7facae8e3a57e7affbe90478f97918cc775834f92e36f5e` | `6db3fa953e0b06c4c71d6c9cdef2c5db6b2a36d53e6cd1e4081a44dde3d4cc27` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_37_PreSphereSelectedThinning4D.lean` | 117 | `78b42be9e0757e6a5055d5e7b52a2fd55574212820bb4eaad1c6a5407c757f01` | `34721369f7fe0365ddc6a6a28b02e12506f3df608dc31889ef5ab12fa2e178df` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_38_ActualSphereGuardSelection4D.lean` | 197 | `7e5d0f6e6c330a027796ac2e5e0e41bf0b46355549bc0a0214ddfcc4f9b13e11` | `325f65678f12259eb1391bb9a93ba6984cfab550c18a49990ca4ea5d55dd7be1` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_39_PreSphereTailProtection4D.lean` | 140 | `5b87072027296393521cd51ebbcee26a2b746bfc1622ae6505b050626c27b963` | `62e2d0abc29d14896a798e5fa4dece0fa2fc43e4e67c6c3a3346b70a8eff4911` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_40_PreSphereAngularMargins4D.lean` | 111 | `3de129884e8ae500a3f962926f0aa3ba9a8eaad766aed3fdaee5cd6c91a8d75c` | `194a0fe96dd89296cc8fb876fa6469b1f2575c849e631bbc34bf3b71d56068d9` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_41_PreSphereGuideStrips4D.lean` | 144 | `c67df840d2982cd9ca4ccaf19ecb4a15fc31eb6869aa623759467e5cb4f78cf7` | `1d9405d0217ac90a4f93b1683d164db6da2b39dbf88a7befad0f16a135fc72e7` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_42_ProtectedRawGuides4D.lean` | 512 | `2f0c3835885c86a7522d41cacfeece7ee0a29e8845f529b532ad80e67f7b7dc7` | `4c7de90d0b517cb8e7d56464c493f41f0a0df7774f17154bc72ebe9b3c1934dd` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_43_ProtectedRawThinning4D.lean` | 442 | `bd96e73cd8b889cf34c7694e60495429bd406dc864bf2543840e6568efcddb9d` | `17280e44a79bf3c2f0839d2b9c6421ca35e2a916b34d0b44c173f89a86bfeef7` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_44_ProtectedRawPieces4D.lean` | 440 | `27c751202a3cbfcf08d5f009f1e80cfaf6ccf314039d5af2b55aa7dc24e39d70` | `0a554c2d7c5c7493f4a83a498d1de65efe6cb621eddfeac062841f2dd4caa659` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_45_ProtectedRawAssembly4D.lean` | 373 | `097dc6a9e96e89c16053f266271479954a18bc7e0b5e4bef3b36a1c4c35879f2` | `28b13458e22cb618d5f6de604341fbdab770b913def32f4c83a82ccb9f6f9cdf` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_46_ProtectedRawSelection4D.lean` | 80 | `7b6ff24333060b70889f70f68cd333bb8ee066b52f8f45538a6809d69763e2c1` | `e6885148b7da233adc192f8ffb281127e6304022eb241741093dd299201e8d39` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_47_ProtectedExactDual4D.lean` | 160 | `c7fdb835b28feaa45c8f2151bc3c1c4904c2d366db25eaf7a51c73d3e9b72f7b` | `1b488564aae5e9c561a373754b4547d72187b7ddef15945bc4eea63d1572d881` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_48_ProtectedClosedLoc4D.lean` | 218 | `e3dda17e43abbc37fdbb890686a7f0f1fdf44ebd48d28725539d4e1692f70dae` | `713f0ab0103ad783ac3a831a55b5d74bdb75f625cb9d956f6f574d580fb94201` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_49_ProtectedSphereGuardSelection4D.lean` | 189 | `4040e21a0d90a742a7b1a1f0d9f74c6a4186a6cef26f0aaa1ac30646c6522f46` | `c19d32ff40e13e89c7091bf91c19f31d8f603e054cb8160bda2dddd8aade3a53` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_50_LocalPunctureOpenRoom4D.lean` | 78 | `7394e9c4cf73d360c74a3751fc75b183ca80bfad33dd5ad27b6b27c228732b22` | `2ed8f873331c3d0c677d8459f7d22cef9aace308d566e249b18074bf4da61d62` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_51_ProtectedOpenLocalSelection4D.lean` | 66 | `9c1c561f679d42c905f6eede9dbd9cc69dd5cfe1da8ebfac90d53e4c4d2cd012` | `7752c3d2e17fd6db114466b68cc9e41678c0f91b73474c3fd09e0e3b321e1076` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_52_ActualLocalBallClassification4D.lean` | 111 | `89ec735743fe3acff28eede9a7fa03d442d24c2a8434f4c021925d52e85fa279` | `c26d326cc8cb537a23df0ecaba471325c4317e59cc0ff6bd14505d8243e092cd` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_53_BoundedTubeRadius4D.lean` | 554 | `c9c53e1d603571d68bc8d402c3fdaae7ffb8ee15c12e970702503459af376c94` | `5c329b5ae1ed7e3a5ec368c32f2430723e9380baeb74dcb0088fce80ff9658b9` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_54_GuardedBallDetour4D.lean` | 146 | `299ba2960f18ecf3c66651d0c5685724f7da587b77b3b587a1a61128d74cdc70` | `8ef1acfde677a3120983c8ef6ce35be0968633f626bebe65b9e128acb2d67e92` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_55_ConvexGuardPuncturePartition4D.lean` | 112 | `48930c2ea2584b6e865fc3db7230f267836ed8ec941a29f4a6aad899e109a693` | `62ca1b910387b84a367ee8a8f82d2a8e5957fa8cb7927c67b4fdbeeaf41c01ea` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_56_ConvexGuardSafePaths4D.lean` | 102 | `9cd52e16946363a5b217b8097318a31a1047359b0691c1f80ff9c18e694114f3` | `2703ae8d166523dae14d382d7926f3e0310ec3a206ae09d24aba0caab92c2f63` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_57_ActualPartitionedSafePaths4D.lean` | 191 | `57a38f09029a6687cb986a636403e2846283158864a2db53628750db97bc6885` | `b4d5f0471dc4b454c7466cebfa9ddb03fba506637b559b6fa9bd1fed4854cb64` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_58_LocalRadialPatch4D.lean` | 232 | `21f97ed3269a9fadfadf40ad95faa5b2e7cd44c93a8ec83420791d041a7c62a8` | `32e25190c5f319601b40214ae62ca7d1631c982b31d3460794931761baf9e1a3` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_59_LocalRadialClear4D.lean` | 325 | `f8d9ce386d6f339ee30d297b348843acd9d82137d0a1558b912fc7fc5f64ffe2` | `915b783f32c45f99a62489a8232fa46af2e65eec1c08e3e99cd0c2e18ff7e5ab` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_60_FrontierRadialRoom4D.lean` | 71 | `7a74811c0375e12600f1f3455dd4504df2a9d6ee128ae76b01e37be5ecac6feb` | `23e481af825231c0c52cb95e63738d89d662a382d8f6a5160333e67a3792c73f` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_61_SelectedRadialClassifier4D.lean` | 182 | `70ce13043574bcd01caf3f77b318b9bc126aed84184c3728174ab350f9edd5aa` | `0dbfd513bc555bfdbb2c162b0e103f1f4f741d1565834ac4e78fae391a17bc82` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_62_LocalRadialPass1_4D.lean` | 508 | `43da3947a700c3cb5af2a281b739345012c935ab67c5041047ab768500a408fb` | `470a71924ad1cdd32488b4859437165d6fa1843ed58d6a145860563402e1ce12` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_63_SelectedPass1SafePaths4D.lean` | 152 | `9d874b6d2a519bb42a823d3699027e847e524c94d47b880ae5d53cf43e1aa2b4` | `e81245e9923a3462f3ac334e66c21fde7b6629505390b0436091d31b87769382` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_64_MonotoneStage1Band4D.lean` | 488 | `097e035220c14e553e881a137c5db7f45f6479a8f2e48d3a79e6c4511065a0f4` | `ca94ca6f5d971f9d15b9957e03905fd3ed049a5bf051ba634410ca275068a48b` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_65_SelectedMonotoneRadial4D.lean` | 212 | `3a543da3109c611d604749995d68a5b10202c4d7e798cd54399ef64606f79072` | `f8834d5a62d0e4b678f17fb03e852d07912520a3b4fe35eae61965f3933db92f` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_66_ActualSelectedPass1Witness4D.lean` | 130 | `df9e0e93a3609e6dcd9d5af9f27e4da94997be86ccfeea43446da30921328ace` | `48846c70ccf8da1f8c7dbc2301870567d08f5aaf1c50c87106d8a2ca8b82c466` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_67_CompactRadialGuard4D.lean` | 163 | `ec30980e0d1e3c8398ce4b730bffdaefff53d60fab7671f4291f998fe58f2035` | `4ae8199718d94f2cecc81af86a6f584a932516f2ea94a4754d15b5f510f5aa74` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_68_CompactRadialClear4D.lean` | 325 | `61d7e6fda29ed6e18bdc9ada45001badd96d13cdfa467f2ab0ffb89393f10497` | `9a388d86e86b070ea9cb86ee45d4bbd68e6907a4ce0f6f1bca0b9116299fe1c9` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_69_ActualCompactGuardRooms4D.lean` | 178 | `68264920522ec04d66ef62ff5940f528587e953c9d0fa06da428ea4a5bee8fbb` | `52596abec311fc60c9ac2962e5524d3d58c3ada13fc8b3b04bb60ab98f8e2f19` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_70_CompactGuardSpec4D.lean` | 87 | `f7f76a08080d28aba4902340348e818b51e15b90745b5c095ce370fca53992dc` | `4f4bcb9011febc26f2aa73df147c8f32d4c1ca323701b10978f39146b04eac47` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_71_SelectedCompactGuardSpec4D.lean` | 84 | `e4be8fb77459c1955e27edad80bcf5030a3174e957d73071f816a4b32be12851` | `c26831b73d85a665a7b50e46c4ba9a9135a79059d0c859fe7632dc90d72f4dea` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_72_CompactGuardPass0_4D.lean` | 213 | `94ee73c043fa0d6c55829fd1e16e08d7d1a19a71820194a4c1bcbfb74071bead` | `c4179f5305b5ee77cfc2ccbb99720a4d076b4b9691d478518b4a0bc3fcc7d3c1` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_73_CompactGuardPass1Rooms4D.lean` | 129 | `d02d573551350ebb7472ce25392a32d7554bad137490f94c84d7360858254714` | `ce821f6eb469489574fcb3d1823f7f35e3dd64d136980e2de223160f28146d47` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_74_CompactGuardPreservingPass1_4D.lean` | 519 | `83ac2a280f6b2ff33654e892f00e3319b1af74ace43ae40ea98b233f38d1f0f4` | `556d0170997d86df2efceadab46da84dbfe5736fd46b49dc9e81787caaa97bc8` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_75_GuardPartitionNormalRoom4D.lean` | 153 | `6466750dcbf6117f5e91a54b6cbd71c1dad3fd236f6fef0b942bd6343571d83c` | `3add4ac62bbdb6ad889c932acf382b47b2d662e7437233d09e4a8a0123bfe63b` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_76_SelectedCompactGuardHandoff4D.lean` | 278 | `c3832a14f8f3f2b74ebaccc0fd7a8fea3632e95c0a71de2aca9d88266dd9258c` | `7b2f61c710a5abc303864216028fe60754437e787ae9c033cb6c593c0430868d` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_77_CompactGuardPass01Family4D.lean` | 76 | `46265791fc59419a7a76e2065caa4dc56fa84478d1abe1154f61894789f15d39` | `a582c55461018b5cac01a7301fd374084592f1ef02bccfa2696912bb46b14b42` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_78_ActualSelectedPass01Witness4D.lean` | 151 | `9a37b02a78155b0e9e87fbf101d37944b61257d394aa6f25ba5ebec4bafe9ac8` | `f597f8209c1c7ec59ed18ea08c356d4ec31b99cbbafe9f0d354fbfec01dafcc7` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_79_PostPass01ContactMargins4D.lean` | 86 | `0f18d21684e856ca127a45fbbb3f2f5e3a820c1ed732300067dfd6a82119e110` | `e40ae36e48edbd63f8b646e7b88b45b6dc90787ff6d5ad2a292305fdd278f433` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_80_ExactNeckProjection4D.lean` | 92 | `f101cc1bba184ed4bd982afe7d9736aadc50b8f6e6ff90f1a5fc0479dadc5ed0` | `190960878c5aa9c1ad2a3b9c13b50510cef2bb25e0d5ec016c85f1a6f3b53416` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_81_RetainedGuardObstacle4D.lean` | 117 | `7bbd2adf689d227375a97053bb1998e570979abad8ec6e81c9354533c362ac1b` | `cea7542c96d5f85712f8c86ac573c87f5fc24178cee41a97f22eaf5a7f5e999f` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_82_SelectedExactNeckGuard4D.lean` | 289 | `5c9992c0d7e3d68b755d864b6a74037eb2f356014858c4874a9eec8a97616fef` | `de6b4944abd1fdac800f46147e633e92b7611625119f24cf0827c27677a532dd` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_83_ActualGuardMeridianCaps4D.lean` | 191 | `b092c323f4d7dd6870b6b7a2883966db328e74ba6ffe1d8a537ead58e9923032` | `7854d462d2d42a2f4dfa3b41c2a2a2808bddf1ee7827fa7a9a3ac9f68d447268` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_84_SelectedStrictMeridiansWitness4D.lean` | 200 | `475ac1de7760fdc4f1e5c02f7ca91d295d5b9d702e1f02b850b0e0bb9ca3c024` | `bb22820038f7d5bf697796eca79aacdd00f15f509a8f685b3c760f4585dc4969` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_85_SelectedSeamFringeMeridians4D.lean` | 289 | `9822abb783439617d7021cffbc9a602f110d72a392879cedefe726e16b24c304` | `13cab5c99401c2aac4bd82012b0566311ce4e94b8197d4a4e9c45be2585b65b7` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_86_SelectedPass2AGuardSetup4D.lean` | 278 | `4546e8675ab63d12c2e7bd2f34dc7b66d9a94c4664aa7bd3d9a03a24948c207c` | `b99d1dc12a1402e173b2ef5492ecb907b546122be3c0188c338042ce4748dab1` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_87_SelectedPass2AOneLabel4D.lean` | 532 | `b08f1b8bfab9e4dec97da30e061fbfa9040782e926bea057844f2cc0f33a4539` | `265f1f73a49082b6d1fe576e78f8e3be67e2aa7c49f0afff088e7990c0d26c6f` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_88_SelectedGuardPaths4D.lean` | 292 | `741ad7e5e85124d575145674c88629d0e2272d42e7876db994fef48351528111` | `799ea759152382d6d88bccd6ba9defa125783f37e9d51f357cdf2ba5806e149f` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_89_PersistentGuardMargin4D.lean` | 116 | `86874e674c7979f14718a00846e6e6159d5efcbdc9d05a731da7826fe429153f` | `64ab3ae8812dfddd957efae3568c36782dc5e7f047fb804469b610920d78795a` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_90_SelectedPass2ASweep4D.lean` | 246 | `fb3263f05b30e837c7311eacebf652e56cb8b7bfdf74eacdcfba922fd249393a` | `a0b9fe171f5b5b14b4bd575325d4f001c87fe4d8db14d6d941a59f0c4eaece40` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_91_SelectedMonotoneGuardPaths4D.lean` | 347 | `64dbcbbf65e7b96ff67aefcc8800201dedc911a72a8de8280313c7695ca56da5` | `3b720d7d6560591ad80dc81426ed95c843180f547d1225958778c3e22fa41a87` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_92_SelectedExactSepClosure4D.lean` | 199 | `95428023abf3b885d65cc15e1a1e1d0416a1f28bb9c8cf7dc15e7967f012a913` | `PENDING` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_93_SelectedSepFrozenBridge4D.lean` | 30 | `aa1b14454ba52a123d0c15dda360cb0fdbde8afbb8a05559dd7f06c579a34cd6` | `PENDING` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_94_SelectedSepRootAudit4D.lean` | 102 | `8fccef19cefc08471597a575a69c756f7f09f0ec75eb9b11e9471ddc207d9c4d` | `PENDING` |

## Final handoff for this sprint snapshot

- Project-level selected-witness closure is certified by the read-only
  Sub24Trim lane, as documented above. Only that formulation merits
  the downstream 23/24 credit, not the literal universal leaf.
- Our own selected geometry through 91 has 91 current object files out
  of 94 sources and zero source hygiene violations. The dependent
  92–94 retry is still queued (session 87247; shared slot waiter PID
  47259, waiting more than 18 minutes as of this handoff). The last
  own-prefix composite run was blocked on two assembly-level
  elaboration errors in 92, both corrected in source. No build slot
  was bypassed and no sibling process was interrupted.
- The final own-prefix exit-0 / dependency-walk certificate has NOT
  yet been obtained. Do not attribute the sibling certificate
  to the pending own 92–94 modules, and do not mark the literal
  universal arbitrary-S1 leaf or the joint Sub2.5 Ready proposition
  as proved.
