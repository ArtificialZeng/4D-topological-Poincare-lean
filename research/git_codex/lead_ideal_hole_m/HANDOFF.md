# HANDOFF — LEAD-CX-HOLE-M, final follow-up 1 delivery

**Status: DONE for the frozen (M) leaf.**
Last finished milestone: M4 and `AuditIdealHoleM`.
The original theorem and Step 3 as a whole remain INCOMPLETE. No frozen target
or environment was edited. No outstanding obligation remains in this task.

## Exact final theorem

```lean
theorem Poincare4D.IdealDesign.idealHoleM_holds :
  Poincare4D.IdealDesign.idealHoleMTarget
```

Source: `source/IdealHoleM.lean`. Official object:
`objects/IdealHoleM.olean`. Official receipt: `build/IdealHoleM-001.json`,
exit **0**. The frozen target remains owned by `IdealStepThreeTarget`.
The statement has all original frozen hypotheses and quantifiers, including
all quotients qm by HoleModRel and an existential Λ0>1.

`source/AuditIdealHoleM.lean` is the exact-type, owner-module and all-owned
safety gate. `build/AuditIdealHoleM-001.json` exits **0** and its log prints:

```text
OWNED_MODULES  62
OWNED_CONSTANTS  698
IDEAL_HOLE_M_EXACT_FROZEN_TYPE_OWNED_STD3_PASS
idealHoleM_holds depends on axioms: [propext, Classical.choice, Quot.sound]
```

Every constant of all 62 own mathematical modules (private/generated included,
including retained alternate geometry and obstruction modules) is checked safe
and on only those three axioms. The gate throws on wrong theorem type, target
owner, missing owned module/constant, new axiom or prohibited implementation.

## Milestones and exact scope

- M1, accepted by the lead: common-strip identities on both arcs for all real
  r,n; on both hooks for r≤3; unrestricted constant-frame hook identities.
  The discarded all-r common-strip claim remains refuted in HoleFibreObstruction.
- Revised M2: `core_neighbourhood` gives the actual open last-step strip chart
  containing placed disk union closed hole, inside coreU. `tubeStrip_boundary`
  proves agreement on the entire boundary normal plane.
- Revised M3: `ambient_bundle_neighbourhood` gives the open bundle source B
  and actual open embedding. `ambient_cone_homeomorph` identifies its ambient
  image minus the disk with the open `bundleConeRegion` in the level-one base
  times (0,9/8). The base is compact, the gauge zero set is exactly the disk,
  and `disk_radius_proper` gives uniform approach to that disk. The exact
  upper-semicontinuous hole description is `bundleHole_iff_height`, with
  `bundleHoleHeight_spec` and `bundleHoleHeight_face`. `placed_holeRay` and
  `radius_holeRay_model` give exact frozen-ray compatibility and radius=ratio.
  AuditHoleConeAmbient checked all 516 then-owned constants in 40 modules.
- M4: `g_kernel` and `quotient_polar_iff` identify the compact quotient base
  and the radial fibres. `quotientHeight_spec` descends the hole radius.
  `exists_chart_radius` chooses continuous r>q with all rays in B and r<lam1.
  `closedEmbedding_starMap` proves the compact-star injection;
  `open_quotient_modelStar` and `starMap_open_image` prove its open-star image
  open in Xm. `starMap_hole_image` gives exactly qm '' holeSet. The generic
  `chart_of_star_embedding` transports the resulting cone chart. IdealHoleM
  assembles these into precisely the frozen target.

Guidance adjustments: use the actual planar collar and an L-infinity gauge;
restrict to the positive band (0,9/8), where the auxiliary outward cutoff 9/2
is inactive. For M4 resolve the compact star directly by
(z0,t)↦Cone.mk(g z0,t), then descend using its exact fibres, instead of first
constructing a global ConeMap. This is a correct local cone-of-quotient
construction with the original frozen interface. Choose Λ0 equal to the
uniform geometric face-extension L, with 1<L<9/8. No extra hypothesis is used.
The route notes in dev/M3_ROUTE.md and dev/M4_ROUTE.md are historical design
notes; the compiled statements and final audit determine proof status.

## Verification and boundaries

`python3 dev/verify_delivery.py` verified all 67 official receipts against
current source, archived source, log and object digests, checked full audit
coverage, and found none of the forbidden code tokens. All official exits are
0, with no official watchdog kill. Maximum failed-probe count per module is 4.
All failures and successful probes remain archived under dev/probe/runs.

No Git commands or state changes, installs, sub-agents, dependency rebuilds,
toolchain/config/environment edits, or writes outside this task scope were
performed. The 240-second/8-GiB module caps were preserved. Earlier killed
probes were changed or split before retry.

## Official receipts and exit codes

- `build/AuditHoleConeAmbient-001.json`: exit **0**.
- `build/AuditHoleFibre-001.json`: exit **0**.
- `build/AuditHoleM3Ingredients-001.json`: exit **0**.
- `build/AuditHoleRayParam-001.json`: exit **0**.
- `build/AuditIdealHoleM-001.json`: exit **0**.
- `build/HoleAmbientConeChart-001.json`: exit **0**.
- `build/HoleAnchorProperties-001.json`: exit **0**.
- `build/HoleApex-001.json`: exit **0**.
- `build/HoleBodyCompact-001.json`: exit **0**.
- `build/HoleBoundaryFibre-001.json`: exit **0**.
- `build/HoleBundleBody-001.json`: exit **0**.
- `build/HoleBundleChart-001.json`: exit **0**.
- `build/HoleBundleCompact-001.json`: exit **0**.
- `build/HoleBundleCone-001.json`: exit **0**.
- `build/HoleBundleFlow-001.json`: exit **0**.
- `build/HoleBundleGauge-001.json`: exit **0**.
- `build/HoleBundleRadial-001.json`: exit **0**.
- `build/HoleBundleStar-001.json`: exit **0**.
- `build/HoleChartRadius-001.json`: exit **0**.
- `build/HoleChartTransport-001.json`: exit **0**.
- `build/HoleCollarScale-001.json`: exit **0**.
- `build/HoleCollarSides-001.json`: exit **0**.
- `build/HoleCompactFactor-001.json`: exit **0**.
- `build/HoleConeAmbient-001.json`: exit **0**.
- `build/HoleConeChartAssembly-001.json`: exit **0**.
- `build/HoleConeTransport-001.json`: exit **0**.
- `build/HoleCoreParam-001.json`: exit **0**.
- `build/HoleDirectionRel-001.json`: exit **0**.
- `build/HoleFaceBase-001.json`: exit **0**.
- `build/HoleFaceExtension-001.json`: exit **0**.
- `build/HoleFibreCoordinates-001.json`: exit **0**.
- `build/HoleFibreFormula-001.json`: exit **0**.
- `build/HoleFibreObstruction-001.json`: exit **0**.
- `build/HoleFibreRadius-001.json`: exit **0**.
- `build/HoleMGeometry-001.json`: exit **0**.
- `build/HoleModRadius-001.json`: exit **0**.
- `build/HoleModelOpenStar-001.json`: exit **0**.
- `build/HolePlacedSets-001.json`: exit **0**.
- `build/HolePlanarAnchor-001.json`: exit **0**.
- `build/HolePlanarCollar-001.json`: exit **0**.
- `build/HolePlanarFlow-001.json`: exit **0**.
- `build/HolePlanarFlowLaws-001.json`: exit **0**.
- `build/HolePolarLaws-001.json`: exit **0**.
- `build/HoleProfileLift-001.json`: exit **0**.
- `build/HoleQuotientBase-001.json`: exit **0**.
- `build/HoleQuotientTools-001.json`: exit **0**.
- `build/HoleRadialHeight-001.json`: exit **0**.
- `build/HoleRayCoordinates-001.json`: exit **0**.
- `build/HoleRayParam-001.json`: exit **0**.
- `build/HoleRayParamPlaced-001.json`: exit **0**.
- `build/HoleRoundCone-001.json`: exit **0**.
- `build/HoleRoundGeometry-001.json`: exit **0**.
- `build/HoleSmallLevel-001.json`: exit **0**.
- `build/HoleStarHoleImage-001.json`: exit **0**.
- `build/HoleStarMap-001.json`: exit **0**.
- `build/HoleStarModel-001.json`: exit **0**.
- `build/HoleStarOpenImage-001.json`: exit **0**.
- `build/HoleStarResolution-001.json`: exit **0**.
- `build/HoleStarSaturated-001.json`: exit **0**.
- `build/HoleStarValue-001.json`: exit **0**.
- `build/HoleStripLocal-001.json`: exit **0**.
- `build/HoleTubeGauge-001.json`: exit **0**.
- `build/HoleTubeLift-001.json`: exit **0**.
- `build/HoleTubeOpen-001.json`: exit **0**.
- `build/HoleTubeRays-001.json`: exit **0**.
- `build/HoleTubeStrip-001.json`: exit **0**.
- `build/IdealHoleM-001.json`: exit **0**.

## Failed-build counts per module

Every official module has **0 failed official builds**. Probe failure counts
(including manually terminated runs and the missing-object diagnostic) are:

- `HoleAmbientConeChart`: 1 failed probes.
- `HoleBodyCompact`: 3 failed probes.
- `HoleBodyStage`: 1 failed probes.
- `HoleBoundaryFibre`: 2 failed probes.
- `HoleBundleBody`: 2 failed probes.
- `HoleBundleCompact`: 1 failed probes.
- `HoleBundleCone`: 1 failed probes.
- `HoleBundleFlow`: 1 failed probes.
- `HoleBundleRadial`: 2 failed probes.
- `HoleBundleStar`: 1 failed probes.
- `HoleCompactFactor`: 2 failed probes.
- `HoleConeAmbient`: 1 failed probes.
- `HoleCoreParam`: 1 failed probes.
- `HoleFaceBase`: 2 failed probes.
- `HoleFibreCoordinates`: 1 failed probes.
- `HoleFibreFormula`: 4 failed probes.
- `HoleFibreObstruction`: 2 failed probes.
- `HoleFibreRadius`: 1 failed probes.
- `HoleMGeometry`: 1 failed probes.
- `HolePlanarAnchor`: 1 failed probes.
- `HolePlanarCollar`: 1 failed probes.
- `HolePlanarFlow`: 2 failed probes.
- `HolePlanarFlowLaws`: 1 failed probes.
- `HoleProfileLift`: 1 failed probes.
- `HoleQuotientBase`: 1 failed probes.
- `HoleRayCoordinates`: 2 failed probes.
- `HoleRayParam`: 3 failed probes.
- `HoleRayParamPlaced`: 1 failed probes.
- `HoleRoundGeometry`: 1 failed probes.
- `HoleSmallLevel`: 1 failed probes.
- `HoleStarModel`: 1 failed probes.
- `HoleStarOpenImage`: 1 failed probes.
- `HoleStripLocal`: 2 failed probes.
- `HoleTubeGauge`: 1 failed probes.
- `HoleTubeLift`: 3 failed probes.
- `HoleTubeOpen`: 1 failed probes.
- `HoleTubeRays`: 2 failed probes.
- `HoleTubeStrip`: 3 failed probes.
- `IdealHoleM`: 1 failed probes.

Every other compiled/probed module has 0 failed probes. Total failed probes:
60. No three-strikes or fifteen-probe cap was reached. The last error for each
failed run is preserved in its run log; every affected final proof module was
subsequently compiled successfully. There is no unfinished milestone.

## Artifact hashes

The full current inventory is in SHA256SUMS, including this handoff. A manifest
cannot include its own digest. Digests of all other created files follow below;
pre-existing TASK/environment/Imp-probe files are excluded. Historical handoffs
and checksum inventories remain under dev/history.

<!-- ARTIFACT_DIGESTS -->

```text
0120dd86a7a334d2a391a4496dd39b837023a9f392f750d242272a0246400416  REPORT.md
568087da3bb4ac207609803e7b205d292634a48658515240fd79c99545a75116  build/AuditHoleConeAmbient-001.json
45a0a52c695a0beb78f7ddff0003fdfd1515264d73073c557375647a6babc3fe  build/AuditHoleConeAmbient-001.log
9b6907fe4fe8ca6fa5b33bc88ebcd62a7669f95fa801bc8ee21a9bbf907f1683  build/AuditHoleConeAmbient-001.source.lean.txt
79f56c188352b22e1ad7ff757271d207882242d623e4535e1746eddd980f4d1a  build/AuditHoleFibre-001.json
8443c4074359539966560c8799d42edd43a7c282faee87c33be215065cc08539  build/AuditHoleFibre-001.log
35e136a79903e8b1f5841976abb1a344ff6c160aceb9f770519aec147bf7aee1  build/AuditHoleFibre-001.source.lean.txt
bc5b9b9e9c928723af260f1c1a758867defecf8eb65eb70f5303ddf58f048ffa  build/AuditHoleM3Ingredients-001.json
0fe3b78fcfd75c1b3b1257b4537e0050f002a34123f1520e57c8310aad32e335  build/AuditHoleM3Ingredients-001.log
656502aae36b307f1ea2745cf6494a652dc7f4c7a73f17ea34f7860008db7d0e  build/AuditHoleM3Ingredients-001.source.lean.txt
8df6a680c6354f344fcb59788b08aba225ba57a346d8ce9e5bd98afd3bf1b1f4  build/AuditHoleRayParam-001.json
1bd471cb8c7b1611f61cba6cded3014054afc96747c25df76d228b24a0d52ffc  build/AuditHoleRayParam-001.log
2e6bca01a380bde4d74df6dc41887cb0f7f92b9a1e032cef9d54da75a05c64de  build/AuditHoleRayParam-001.source.lean.txt
4b1a096c191243b4ac0f5b598beeebe282788b3140231445f05d8abb38742d0a  build/AuditIdealHoleM-001.json
ea980a8f786a1aab57e6a975345168222f4ab885cbe3b4b7183f0a44c6aa68bd  build/AuditIdealHoleM-001.log
21366bf90cf496f3bac68f68e9926b545ea734b6382dcdf61c49d7108127e58e  build/AuditIdealHoleM-001.source.lean.txt
96bc27c347b7ca2851f197226f83fc652af6e0cfed424f9f10003e292b55310a  build/HoleAmbientConeChart-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleAmbientConeChart-001.log
d52be8477d367ab4bff41c2bf1facea6b92eaffc6ad0bc2cc5c3db5276152469  build/HoleAmbientConeChart-001.source.lean.txt
7746d6aac63ea2ad5a104a4c46abc8d05294ea74b566c56c504cfd48f9ca2575  build/HoleAnchorProperties-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleAnchorProperties-001.log
10283c9c723429ca3a2ffff254f67e870a18d8355c3c7b315ae4c25435891c83  build/HoleAnchorProperties-001.source.lean.txt
5ba44374c143ea213c59540e437ca333e040080bf1932e4ab5a99ca3434d7aab  build/HoleApex-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleApex-001.log
7cc394da2e3ef239ba40fa58ca074b1822d8dbf8a6f006e9a2501ce8eeb1f1a9  build/HoleApex-001.source.lean.txt
e695b908fa83ea7fb4aff55c8d62af8dd2dd6915241b63f98171b3c5aa9d6c25  build/HoleBodyCompact-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleBodyCompact-001.log
067b1e0160fd9bb53da402998799e743d9c37d8092672ffb5cd8f082ea5f89b0  build/HoleBodyCompact-001.source.lean.txt
2fba01ecc2034d33fc868b68f7667e084e3eb0aa35864743f4bf67e9fa063728  build/HoleBoundaryFibre-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleBoundaryFibre-001.log
3d03bb565ceea783fbc8b060bdd262b0818cb664ebb955539f669b2d15884261  build/HoleBoundaryFibre-001.source.lean.txt
3e69c0f777030a32af7de60d696f9d60ce80f6c13032581580d0c105998921a6  build/HoleBundleBody-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleBundleBody-001.log
551418d2052f31afcd1a6529c35e6c8059fc853e0ca330b6dcf1e9e56ee7c4fb  build/HoleBundleBody-001.source.lean.txt
fa23dccbd530b0207a13ccaf07f07fa7935d09ca49e06c9a64665d012691f3d7  build/HoleBundleChart-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleBundleChart-001.log
0481d2f51189c049743b10cf4c10fcefba2a0978216645dd371ea7588224c972  build/HoleBundleChart-001.source.lean.txt
d76f9dbc98ec92e22258cc85a7e8877e287cea584035c2494ea0a3ea2f985650  build/HoleBundleCompact-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleBundleCompact-001.log
5bf9617c365651db1405498460d7acb667528850cc89cee520147311bde7c775  build/HoleBundleCompact-001.source.lean.txt
e91f11ccc940db73a06c7dedb27276f2fac897390361c9700e159e71fde64a8a  build/HoleBundleCone-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleBundleCone-001.log
6c11fbd6342dd8667415a5c02a350d9ce64359b8efb71480985f2957979a4c4f  build/HoleBundleCone-001.source.lean.txt
f85b0ec6578f5cf8abf5a514cc9ca33e7e13e3041bdabd150bb0bb8ab0dc3010  build/HoleBundleFlow-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleBundleFlow-001.log
a01c8cb130aae02bc05882d928cdd91d6ad9f68fea5d654ba4fb1fd3c8b5c28f  build/HoleBundleFlow-001.source.lean.txt
a2130bfe0ef5aecfd30ea985ceafb0b9416a253589baf46b89866002c88f569c  build/HoleBundleGauge-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleBundleGauge-001.log
c1da0b82978e2773bebe6afb8aeeb0673b103f4431a85545712debac18f888cf  build/HoleBundleGauge-001.source.lean.txt
5ab22691d72d0becbd8a3561b7889abee440efc345de54a2776053d032bb6f9e  build/HoleBundleRadial-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleBundleRadial-001.log
ed4a1c53e1fb95e831c4f6b8e41d05ea18a25bc139cf5051c833a47d44c636ff  build/HoleBundleRadial-001.source.lean.txt
a1f38b5238fe3543ca5ec75f66e16114e967b039386040255c3ceee29644418f  build/HoleBundleStar-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleBundleStar-001.log
cba50d5ec98f5b8d4f4edfc58d9f08347aff2868109ba6e490db333727dbde07  build/HoleBundleStar-001.source.lean.txt
56e80d3226f91912423e15e628486bb59d74b727b3b1a48e82ad2d46ab54f4f7  build/HoleChartRadius-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleChartRadius-001.log
9e2008aef4dd1c182ae98b14bc6cb5e280bbcd312da69cfe8cfef25ccda0f77e  build/HoleChartRadius-001.source.lean.txt
aa2cc612f6996e9728a4b28238e6a41139f0e65b53078b393dab6f44786d23a9  build/HoleChartTransport-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleChartTransport-001.log
ed77afddbb4b31a66a35a32e6dfabd374958bc2d28c5e6e96b1e53b2910141a8  build/HoleChartTransport-001.source.lean.txt
474309c6dcf6f14adc0ff09492fe7d3858f7da58ca147801ec4256b65e813401  build/HoleCollarScale-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleCollarScale-001.log
e64fb8142f670788babcbc945900c16965e19692b9aab883c814c16703e79018  build/HoleCollarScale-001.source.lean.txt
ac0899c72ba5f8b3f20ac6f79f941f662002d61eeeabee06f6a36fdecfe8819a  build/HoleCollarSides-001.json
b3de8e606f8b05d84be9533f38a825875c268c929f701dd98b224eed4e32edb3  build/HoleCollarSides-001.log
bef63c2d125480fe5808e16efa649aaff8f4237cbbb60992340ebaa8c1981d88  build/HoleCollarSides-001.source.lean.txt
1de61534805e920910bd45127ec479291049665f03af5de29ecc01f8b98d22e5  build/HoleCompactFactor-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleCompactFactor-001.log
1b4691142bb5ab211fe42e216102aee384f5fa5a6d4f5ecdb38fad09ff06bab9  build/HoleCompactFactor-001.source.lean.txt
c2dc24e41c8db964b763eab7c04e08e5e318fd2cc362e2c226e61aa31a813cc8  build/HoleConeAmbient-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleConeAmbient-001.log
1f150d6d972e58e81c1c9d2b29294d89654c80274edb68a3e7ce266766de7f38  build/HoleConeAmbient-001.source.lean.txt
1f8b7ad4322b1eab506a66970e198e277f4fe2dc8ab26a9102f94064a36ecfa5  build/HoleConeChartAssembly-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleConeChartAssembly-001.log
f6f76d7a20924f353b6278acc72a8b458af7c289ed521331d2f96c1de13fc58a  build/HoleConeChartAssembly-001.source.lean.txt
4aa4020357602c0ca5c1b2b5efe918866d31f49152f280eab3772c0d706b028f  build/HoleConeTransport-001.json
7c4189dc0c9a3d167714acb19637a0f3ca835ca6c9ffe354fc058d151d30bfa5  build/HoleConeTransport-001.log
1322f2d9b6f61d8823338138ac235f3e30a0dcdf3ff84b220b96056b54e5c3c5  build/HoleConeTransport-001.source.lean.txt
e55634b0459647e7c533e1ecf01f156214607d09b8804b531a85719db2d55534  build/HoleCoreParam-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleCoreParam-001.log
2315e87ccf91a9da7313e3f61b9a83474683972a1133ca6c89b203c26b7e4540  build/HoleCoreParam-001.source.lean.txt
e1471db3da44349293e65d1c157f2802f86c79a1a36a844122a7a0f802ddbb64  build/HoleDirectionRel-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleDirectionRel-001.log
fd9494b1cfea1fcf33e46386ffd11162d7f081e42dc5ca8359c35a3b31dcf199  build/HoleDirectionRel-001.source.lean.txt
ce98bbf26d1b5e38530330c39d54e5e4bf9d3f0178e2e04e1f0d6f10a2c57d50  build/HoleFaceBase-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleFaceBase-001.log
019d8c873d48406a6cbcfdade56eda9a6e64ab2494fec4cb16946af0f3442646  build/HoleFaceBase-001.source.lean.txt
9f554c4244b447ac8dd491e81f9eace27896f986a517b105d5b325392df8accb  build/HoleFaceExtension-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleFaceExtension-001.log
5f8894d2ba6186eb16eac70134de36a580218172b37f15e2ef638e5a6ed2a042  build/HoleFaceExtension-001.source.lean.txt
aee9e9e585f7049f1ab7df34d4ffa35e85bf6faee3d2757334bbfeedabdcc738  build/HoleFibreCoordinates-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleFibreCoordinates-001.log
bb4e3951a45b3a36ac16149f155982b7f307cef21362f5d5f5f0e9f66177c7af  build/HoleFibreCoordinates-001.source.lean.txt
56dcc3b5a34cbb0e3eed8334b69ce0a1fa3078c3d64c9558085c709d3a8a24ed  build/HoleFibreFormula-001.json
196727c6da3d701b48737cbe1cd4b4a56876052bf9b7060500cc643c2c89362b  build/HoleFibreFormula-001.log
4d81f0bc888763bf55f5ac1013a63da9b292e3d5c72fb271fd585afe59ec8232  build/HoleFibreFormula-001.source.lean.txt
91340f7af63671356e344596821ac08368acd6579b30706b9884414d910c59fb  build/HoleFibreObstruction-001.json
19387f6d53165138524aca039f8b83f519d7017e613f3d391a14255288e2b156  build/HoleFibreObstruction-001.log
be679faff78b38db43c24111de480645fce057d031b5d26661ad22e5f8cb2dc5  build/HoleFibreObstruction-001.source.lean.txt
f998b53170a3292d127998fc88d07c2c6e50b8559537e04b31047ee7ee689588  build/HoleFibreRadius-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleFibreRadius-001.log
f5b2c02a21e3c41cc7bb1f56bde0377d11a6d98415a65962074f199210eb7020  build/HoleFibreRadius-001.source.lean.txt
88059b58ee49e836ede77ada3f5564e072a3c3cbc0aa9b45d18dafd02b573d91  build/HoleMGeometry-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleMGeometry-001.log
8205e22b761290e3abcf3b628977182bda98872597b330b634f4ac090fbbc5b7  build/HoleMGeometry-001.source.lean.txt
9b005ec384b134030fbddd45bd0c9d393b5f827de8f527e54b4e3f67b651f46b  build/HoleModRadius-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleModRadius-001.log
130782992d5322aed839b0592497fdc56fd0c04fa4c42e52d957c9520dcb1c0f  build/HoleModRadius-001.source.lean.txt
e63c6535a2a9acdee0711c0f102780985a5f9e7946c600b69775aa39c93fe007  build/HoleModelOpenStar-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleModelOpenStar-001.log
1b8f1cf8e680d968d08b666e8b497b75a4f1a368d433dafdb777f8256e5559e3  build/HoleModelOpenStar-001.source.lean.txt
20b5a44062a6ba00e9135ea5705c5df8749bdf800fad2f2d6f8ba621b492148a  build/HolePlacedSets-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HolePlacedSets-001.log
d2cb1b4be5e50ad4e37538215e9bd93ef01dd6e28465ca800eaf9916c1f27463  build/HolePlacedSets-001.source.lean.txt
cbaa42a795f09af9b76a980099169bd072a504f60e7e145ae35bf300b59608a8  build/HolePlanarAnchor-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HolePlanarAnchor-001.log
fcffacbd0f577ef99b7923827789163e8575d73d53e7b2968476a07d2ec06893  build/HolePlanarAnchor-001.source.lean.txt
d83f150fe2e7d9e7afbb6466816d7a0a68d0c8b562cd7ce267ff662e553b719b  build/HolePlanarCollar-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HolePlanarCollar-001.log
9d8493ae6948fb4fd9bfe7cd59d64217019b164445df3aaf8a30e4612b5d5ccf  build/HolePlanarCollar-001.source.lean.txt
ca35295fe5455360a0735b18d67e44a10b281ac2dfdf57e33b7c32e1e9a0e080  build/HolePlanarFlow-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HolePlanarFlow-001.log
915e60814f18419274df1be13c73ddc1fae4fc8a68a874a7e93be57e0330175f  build/HolePlanarFlow-001.source.lean.txt
f3d60da970065b21d2fd76f9471c333de844cc19347d205dd00432d4230bb520  build/HolePlanarFlowLaws-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HolePlanarFlowLaws-001.log
0c0c43b971fcce7aa5e57275cb05b412d2496d78628b105c96e7171e895e86ee  build/HolePlanarFlowLaws-001.source.lean.txt
3b310039086b3d97eb6907aa16b96e239d4eb2ba996d56812189a2746ed74d79  build/HolePolarLaws-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HolePolarLaws-001.log
3ac1a6fb1e004d48ab3d35017d0cb3ce1e7ad88987dcf001a39137f6a976e70e  build/HolePolarLaws-001.source.lean.txt
aa6183ede051ebee66081115c35af876a0140edbe551b4e8a6ba668a94fcaf3b  build/HoleProfileLift-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleProfileLift-001.log
92a94f2f9ea8e034044d23611e569c35c65bfaafa6e5994ac77253a219bf7716  build/HoleProfileLift-001.source.lean.txt
80be044fab03164f3237a80a87a705b7e846871edead0723cb3850a5789533d8  build/HoleQuotientBase-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleQuotientBase-001.log
7a5c925a8812aee0891d05b3efe7f17285db6be62d7c96a53734a1ad5b762a80  build/HoleQuotientBase-001.source.lean.txt
65f156791cd3ef569f908787d7f2b27fd5be30a982dc59ba8b32efb5064548fb  build/HoleQuotientTools-001.json
fb2774b2262f949af0ccbdd145b132b4c6ec95ccad06c8606380945560ddb457  build/HoleQuotientTools-001.log
03639f501bfc43eec4542c239ebba5c000a28210f6eeae03035c00b643671ef3  build/HoleQuotientTools-001.source.lean.txt
7924f436cdeccc63a1674111573d3bf0af72a4e54292f101c0c1a2c2aa72866f  build/HoleRadialHeight-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleRadialHeight-001.log
5a38aea55a0e09493952426a0f4a1899375a7e10b87aa02fa1e9d6933175cf03  build/HoleRadialHeight-001.source.lean.txt
94237334a5eaea7df6f11f68e26125aea1c5be20f38982493972d11bd4c7cd9c  build/HoleRayCoordinates-001.json
9402f923d403ecfa796f60d1228467f9dabf0ba5e4d87423b0991a724e838d0f  build/HoleRayCoordinates-001.log
c9a4b74c568247e6c84c42a972d2277be4a73e47a5615dd38ddb2c3b92716952  build/HoleRayCoordinates-001.source.lean.txt
ecfcdc9766888fdb88fd2c7c0d63709f3b53b27e5f95a2a1a163ae22d4630d12  build/HoleRayParam-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleRayParam-001.log
fc75fe77cacb3c437adf40dcf922f3d7b4b015d7d05190f9d05fa2b97b63b14e  build/HoleRayParam-001.source.lean.txt
253ce9a3f7537732e3bca0ad2b0e214572d52b199666f40b1e025c5db06591ce  build/HoleRayParamPlaced-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleRayParamPlaced-001.log
520e13b4a2aa592f5f307ba4c846694742d850aeea6390cad419dcec7cc50ffc  build/HoleRayParamPlaced-001.source.lean.txt
fbe68a79140e3b920ecf5b0d504b3bffc6ca5b29fb6cb4f02c677c6151076ec4  build/HoleRoundCone-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleRoundCone-001.log
9eeb99a22341d01b408657b9da016592f20714c0a42bbcbbc84c42967bb504e5  build/HoleRoundCone-001.source.lean.txt
b72f4df22e99f52b7f10587fe9eec5df9a69a0cc7d239f72a2c7868c62a794c8  build/HoleRoundGeometry-001.json
d8bf96ab5b73683c952f9e90e90a52a60d5f0d55a884c11950f91e49c86b944b  build/HoleRoundGeometry-001.log
8dd09c40331f5ef5dc367c8a240a86a5258132cffbb07dccd271e277153f1b7d  build/HoleRoundGeometry-001.source.lean.txt
076213e8e03f5ab2695209222531c42790d296bd3eb2c0908268bb4ca5b712b6  build/HoleSmallLevel-001.json
594fda8430ab68870d0160062f024e3d162f882ce225aa943e9fd02698420e71  build/HoleSmallLevel-001.log
0195da89432810364ad284103204341da5e41df30f24ad8f0ae939d3ef5a2a1c  build/HoleSmallLevel-001.source.lean.txt
5bffe26f221e4e0bf19226f0555123960161aeb536c47f0635abc23aa5b61c45  build/HoleStarHoleImage-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleStarHoleImage-001.log
2d5ff012b1c9d3b6d8875796fdb7e30c57a34e2b37a9e51b3e05a9b540a39262  build/HoleStarHoleImage-001.source.lean.txt
b467d7aacd77e1a64ec7bb6000ecf8a2bff9faf372556960e8a2dec42e344861  build/HoleStarMap-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleStarMap-001.log
5044352bb31b71f011fb8012b90457ec8c99001df214e1448afb37010b79fd11  build/HoleStarMap-001.source.lean.txt
75491b353ce6fee0b7f76e5e6b1fa5f4cd30139ea2c943da3f8294c15df30d03  build/HoleStarModel-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleStarModel-001.log
0bea78d1a850e1388f1c71188c5e2d2c06ba53b8a561775a8cab90925edbc249  build/HoleStarModel-001.source.lean.txt
ae387dad9491297735b656ee4f4e82adfa8570d162a67a12bcae9844b0c6fada  build/HoleStarOpenImage-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleStarOpenImage-001.log
400882cc9c1145b073306f7fbd978312bdde125e2f6bd7f4d4baef85b6a41adf  build/HoleStarOpenImage-001.source.lean.txt
5393f8717ee39b1260afe8da4d4a90ec3cf60f2d084280e67b7677814d88c978  build/HoleStarResolution-001.json
880f280d0011f8abf2b8c8db6237db54bd0e56da3ba8cb0c7d301baebf3bf169  build/HoleStarResolution-001.log
78952eea3ba6e4e95758cd53f82883fa15c1a2825487b1b804264954cda34284  build/HoleStarResolution-001.source.lean.txt
b346768c6cffbbf0411f018c27959cde7f616226fc95cc6f000b15ae442b131e  build/HoleStarSaturated-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleStarSaturated-001.log
93f191bb76fab32c0c888b792a03e42b36eb1efa8d37d5e3314b73439d49320a  build/HoleStarSaturated-001.source.lean.txt
f381c60dcc822361ac21602b2fe44c7d7e6149f2802445fecab1197b3f0690e2  build/HoleStarValue-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleStarValue-001.log
cfdd392aec5526684fdac8f4f7177d5b068cb63370676ebeb4ca4b598b7ac29e  build/HoleStarValue-001.source.lean.txt
1bd7c2e44565900b76e63f9e42fdec7da26689f3857534da8bfca8e593674c7b  build/HoleStripLocal-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleStripLocal-001.log
eb6f7f6e5bd71fec535e5c6f803262b6debb1358570707e36eb563a098c10f78  build/HoleStripLocal-001.source.lean.txt
e14e9fea7454c7d10f850f9ce4ad7fccbfb096c28c4d43c62bb16e7734061666  build/HoleTubeGauge-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleTubeGauge-001.log
9cdd3d55d35820b842309f839dda221785556c8c72d84aa827988095c8735932  build/HoleTubeGauge-001.source.lean.txt
ce414d71b1c8fdf032ffbd1119507a021aa16d8dff8fc3a79fd981af653cd30b  build/HoleTubeLift-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleTubeLift-001.log
b5ea509e87d7f38e7686e162141a6157eb10ee69627f03852ec0f9314e643171  build/HoleTubeLift-001.source.lean.txt
c9e020fbb3bdd82e4315fb5f7cefff9bf44b66d6fc3a318adc306baeab943adc  build/HoleTubeOpen-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleTubeOpen-001.log
abcbc4a41844261c9ae59fd27475843b9f37508707d31bb1e9edf423f907f488  build/HoleTubeOpen-001.source.lean.txt
75c02785345af9909c5d44e2893df0e9ea15b78c2b58bdf801cec470751791a6  build/HoleTubeRays-001.json
54006d06704d03fcb757e9bbb9780d8c7264b5b3afcc9541ef1f365c3f3bcb39  build/HoleTubeRays-001.log
c7f3de21e22b1d6ce4a5b74faa3d34fcfced256aa39b25a3b7e78914f551b1c7  build/HoleTubeRays-001.source.lean.txt
c5ae0af910286a36f4712eed2069741447c8d12153faff548516cc85e7b246df  build/HoleTubeStrip-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleTubeStrip-001.log
c6cff0748df643e95e77007a85a1f22fbdc084e96b5def0a0e6cc1bc1f14a8bf  build/HoleTubeStrip-001.source.lean.txt
869655607f44b8259db7f311f6c143a2f0784aca902e35eb85f72ffb328023a2  build/IdealHoleM-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/IdealHoleM-001.log
84ad7f56f038d946bb5a52d728353e8adc86b8630a62d099c49144eb4df45e70  build/IdealHoleM-001.source.lean.txt
7b773d63903e4cd1f1212a55de340d303d406564eb3c93ed24bea97dc190c7a8  dev/M3_ROUTE.md
0d260c32982b95ce3cb68f0b5bfd1444aa580031e33f187111a596bc29c5ddfe  dev/M4_ROUTE.md
658857662b362bf08b718a1e0c1a3c387397153e591fb493540c91920b6115e5  dev/history/HANDOFF.followup1-m2.md
4338b7f947ba2a9597041c6c46937418d49125e77e9c745457b228bf5900c1d1  dev/history/HANDOFF.followup1-m3.md
0790825f8c068977803b341e3b774a1f93d23f46689536c7fc4ec0105eb70ddd  dev/history/HANDOFF.md.followup0
a40e52e3eaf78791726935c8555ce490a28e4ab2f5cb289ab04ee90e77419eb8  dev/history/HANDOFF.md.followup1-M1
9b17adb1b72328e373695f29d9664d91fcb94a2145e2e1775e907c7ccefd1c0f  dev/history/REPORT.md.followup0
d31ada03647f80c64b1a2dbe0b5c6982e820cf75e4b7bb9a958da1d134664b22  dev/history/SHA256SUMS.followup0
d52be8477d367ab4bff41c2bf1facea6b92eaffc6ad0bc2cc5c3db5276152469  dev/probe/HoleAmbientConeChart.lean
10283c9c723429ca3a2ffff254f67e870a18d8355c3c7b315ae4c25435891c83  dev/probe/HoleAnchorProperties.lean
7cc394da2e3ef239ba40fa58ca074b1822d8dbf8a6f006e9a2501ce8eeb1f1a9  dev/probe/HoleApex.lean
067b1e0160fd9bb53da402998799e743d9c37d8092672ffb5cd8f082ea5f89b0  dev/probe/HoleBodyCompact.lean
bcc7799a8ccce5578f681133ce9976bd8d7bb63009a71bbb0cf9987aa51284ac  dev/probe/HoleBodyStage.lean
3d03bb565ceea783fbc8b060bdd262b0818cb664ebb955539f669b2d15884261  dev/probe/HoleBoundaryFibre.lean
551418d2052f31afcd1a6529c35e6c8059fc853e0ca330b6dcf1e9e56ee7c4fb  dev/probe/HoleBundleBody.lean
0481d2f51189c049743b10cf4c10fcefba2a0978216645dd371ea7588224c972  dev/probe/HoleBundleChart.lean
5bf9617c365651db1405498460d7acb667528850cc89cee520147311bde7c775  dev/probe/HoleBundleCompact.lean
6c11fbd6342dd8667415a5c02a350d9ce64359b8efb71480985f2957979a4c4f  dev/probe/HoleBundleCone.lean
a01c8cb130aae02bc05882d928cdd91d6ad9f68fea5d654ba4fb1fd3c8b5c28f  dev/probe/HoleBundleFlow.lean
c1da0b82978e2773bebe6afb8aeeb0673b103f4431a85545712debac18f888cf  dev/probe/HoleBundleGauge.lean
ed4a1c53e1fb95e831c4f6b8e41d05ea18a25bc139cf5051c833a47d44c636ff  dev/probe/HoleBundleRadial.lean
cba50d5ec98f5b8d4f4edfc58d9f08347aff2868109ba6e490db333727dbde07  dev/probe/HoleBundleStar.lean
9e2008aef4dd1c182ae98b14bc6cb5e280bbcd312da69cfe8cfef25ccda0f77e  dev/probe/HoleChartRadius.lean
ed77afddbb4b31a66a35a32e6dfabd374958bc2d28c5e6e96b1e53b2910141a8  dev/probe/HoleChartTransport.lean
e64fb8142f670788babcbc945900c16965e19692b9aab883c814c16703e79018  dev/probe/HoleCollarScale.lean
bef63c2d125480fe5808e16efa649aaff8f4237cbbb60992340ebaa8c1981d88  dev/probe/HoleCollarSides.lean
1b4691142bb5ab211fe42e216102aee384f5fa5a6d4f5ecdb38fad09ff06bab9  dev/probe/HoleCompactFactor.lean
1f150d6d972e58e81c1c9d2b29294d89654c80274edb68a3e7ce266766de7f38  dev/probe/HoleConeAmbient.lean
f6f76d7a20924f353b6278acc72a8b458af7c289ed521331d2f96c1de13fc58a  dev/probe/HoleConeChartAssembly.lean
1322f2d9b6f61d8823338138ac235f3e30a0dcdf3ff84b220b96056b54e5c3c5  dev/probe/HoleConeTransport.lean
2315e87ccf91a9da7313e3f61b9a83474683972a1133ca6c89b203c26b7e4540  dev/probe/HoleCoreParam.lean
fd9494b1cfea1fcf33e46386ffd11162d7f081e42dc5ca8359c35a3b31dcf199  dev/probe/HoleDirectionRel.lean
019d8c873d48406a6cbcfdade56eda9a6e64ab2494fec4cb16946af0f3442646  dev/probe/HoleFaceBase.lean
5f8894d2ba6186eb16eac70134de36a580218172b37f15e2ef638e5a6ed2a042  dev/probe/HoleFaceExtension.lean
bb4e3951a45b3a36ac16149f155982b7f307cef21362f5d5f5f0e9f66177c7af  dev/probe/HoleFibreCoordinates.lean
4d81f0bc888763bf55f5ac1013a63da9b292e3d5c72fb271fd585afe59ec8232  dev/probe/HoleFibreFormula.lean
be679faff78b38db43c24111de480645fce057d031b5d26661ad22e5f8cb2dc5  dev/probe/HoleFibreObstruction.lean
f5b2c02a21e3c41cc7bb1f56bde0377d11a6d98415a65962074f199210eb7020  dev/probe/HoleFibreRadius.lean
8205e22b761290e3abcf3b628977182bda98872597b330b634f4ac090fbbc5b7  dev/probe/HoleMGeometry.lean
130782992d5322aed839b0592497fdc56fd0c04fa4c42e52d957c9520dcb1c0f  dev/probe/HoleModRadius.lean
1b8f1cf8e680d968d08b666e8b497b75a4f1a368d433dafdb777f8256e5559e3  dev/probe/HoleModelOpenStar.lean
a94001a18fd442e1482579ab235eae3826cc2f3064d71737a14e40c0657756ea  dev/probe/HoleParamImports.lean
d2cb1b4be5e50ad4e37538215e9bd93ef01dd6e28465ca800eaf9916c1f27463  dev/probe/HolePlacedSets.lean
fcffacbd0f577ef99b7923827789163e8575d73d53e7b2968476a07d2ec06893  dev/probe/HolePlanarAnchor.lean
9d8493ae6948fb4fd9bfe7cd59d64217019b164445df3aaf8a30e4612b5d5ccf  dev/probe/HolePlanarCollar.lean
915e60814f18419274df1be13c73ddc1fae4fc8a68a874a7e93be57e0330175f  dev/probe/HolePlanarFlow.lean
0c0c43b971fcce7aa5e57275cb05b412d2496d78628b105c96e7171e895e86ee  dev/probe/HolePlanarFlowLaws.lean
3ac1a6fb1e004d48ab3d35017d0cb3ce1e7ad88987dcf001a39137f6a976e70e  dev/probe/HolePolarLaws.lean
92a94f2f9ea8e034044d23611e569c35c65bfaafa6e5994ac77253a219bf7716  dev/probe/HoleProfileLift.lean
7a5c925a8812aee0891d05b3efe7f17285db6be62d7c96a53734a1ad5b762a80  dev/probe/HoleQuotientBase.lean
03639f501bfc43eec4542c239ebba5c000a28210f6eeae03035c00b643671ef3  dev/probe/HoleQuotientTools.lean
5a38aea55a0e09493952426a0f4a1899375a7e10b87aa02fa1e9d6933175cf03  dev/probe/HoleRadialHeight.lean
c9a4b74c568247e6c84c42a972d2277be4a73e47a5615dd38ddb2c3b92716952  dev/probe/HoleRayCoordinates.lean
fc75fe77cacb3c437adf40dcf922f3d7b4b015d7d05190f9d05fa2b97b63b14e  dev/probe/HoleRayParam.lean
520e13b4a2aa592f5f307ba4c846694742d850aeea6390cad419dcec7cc50ffc  dev/probe/HoleRayParamPlaced.lean
9eeb99a22341d01b408657b9da016592f20714c0a42bbcbbc84c42967bb504e5  dev/probe/HoleRoundCone.lean
8dd09c40331f5ef5dc367c8a240a86a5258132cffbb07dccd271e277153f1b7d  dev/probe/HoleRoundGeometry.lean
0195da89432810364ad284103204341da5e41df30f24ad8f0ae939d3ef5a2a1c  dev/probe/HoleSmallLevel.lean
2d5ff012b1c9d3b6d8875796fdb7e30c57a34e2b37a9e51b3e05a9b540a39262  dev/probe/HoleStarHoleImage.lean
5044352bb31b71f011fb8012b90457ec8c99001df214e1448afb37010b79fd11  dev/probe/HoleStarMap.lean
0bea78d1a850e1388f1c71188c5e2d2c06ba53b8a561775a8cab90925edbc249  dev/probe/HoleStarModel.lean
400882cc9c1145b073306f7fbd978312bdde125e2f6bd7f4d4baef85b6a41adf  dev/probe/HoleStarOpenImage.lean
78952eea3ba6e4e95758cd53f82883fa15c1a2825487b1b804264954cda34284  dev/probe/HoleStarResolution.lean
93f191bb76fab32c0c888b792a03e42b36eb1efa8d37d5e3314b73439d49320a  dev/probe/HoleStarSaturated.lean
cfdd392aec5526684fdac8f4f7177d5b068cb63370676ebeb4ca4b598b7ac29e  dev/probe/HoleStarValue.lean
eb6f7f6e5bd71fec535e5c6f803262b6debb1358570707e36eb563a098c10f78  dev/probe/HoleStripLocal.lean
9cdd3d55d35820b842309f839dda221785556c8c72d84aa827988095c8735932  dev/probe/HoleTubeGauge.lean
b5ea509e87d7f38e7686e162141a6157eb10ee69627f03852ec0f9314e643171  dev/probe/HoleTubeLift.lean
abcbc4a41844261c9ae59fd27475843b9f37508707d31bb1e9edf423f907f488  dev/probe/HoleTubeOpen.lean
c7f3de21e22b1d6ce4a5b74faa3d34fcfced256aa39b25a3b7e78914f551b1c7  dev/probe/HoleTubeRays.lean
c6cff0748df643e95e77007a85a1f22fbdc084e96b5def0a0e6cc1bc1f14a8bf  dev/probe/HoleTubeStrip.lean
84ad7f56f038d946bb5a52d728353e8adc86b8630a62d099c49144eb4df45e70  dev/probe/IdealHoleM.lean
751758eb838d650791088b692a9b4a04f0b0487c2480d80d56e3baedd10e8251  dev/probe/objs/HoleAnchorProperties.olean
69410238e2694f9626e42751120ef994cc052eb6caf382935ff8ad92fa50bb82  dev/probe/objs/HoleBodyCompact.olean
0f005f521d2f7fa2682c95f54cfcf4e1931f96850f66a82ed86b73f649795ebe  dev/probe/objs/HoleBoundaryFibre.olean
08df30293d5c843944d6afc57e9a7e8249f8482482df2d143b76cae88e2251ed  dev/probe/objs/HoleBundleChart.olean
ed47fdae5d19250fb857349fd67dcb2687c89256de6f4fc716c4788bcdda8958  dev/probe/objs/HoleBundleCompact.olean
769a88fa572d0b152fc77aa26cab9f550d194d5822ae301c2192f4a45405ee42  dev/probe/objs/HoleBundleCone.olean
b0031c7c219c9ecbf464cad68221688bbc145b4696b5eace46e5e659490319ce  dev/probe/objs/HoleBundleFlow.olean
c29ecf35e1a8be4776c59b56ca80ea2e3f68e8f006f6b6c8cd45cff9dd207697  dev/probe/objs/HoleBundleGauge.olean
bfc7001116ef47192b872c206f8333a7d0ea70f873361f0fd83eb9999843c36d  dev/probe/objs/HoleChartTransport.olean
6d2f7ca5633c408020bb5049c88f0fc503112f170909bc979234bc2327b32748  dev/probe/objs/HoleCollarScale.olean
46ec623e2e57ea2e37bae5969aa458ba16f7272125b680d63aad5b378c11eab0  dev/probe/objs/HoleCollarSides.olean
139353f7cf6b22a4905a57a94c3d5f2835f298479584935e7b57ecf43c1da547  dev/probe/objs/HoleCoreParam.olean
729b440fc84c86cedf2b24d25e99eaf318273108d60b77e28b5731925ff6f568  dev/probe/objs/HoleFibreCoordinates.olean
833374b846eccbd55dfdd78373fa861f7bbcd23c74ad2c5fb4d9df8a335988ca  dev/probe/objs/HoleFibreFormula.olean
51f6e95d8e58aee9a9863625505ea94a7f291b338a111e8a1e20d1becf8e1aa5  dev/probe/objs/HoleFibreObstruction.olean
acf0f69928923ca0640e5bf49e32d3983ed995cebf85f9052fad73edac55b4d0  dev/probe/objs/HolePlanarAnchor.olean
65259ec4b284bc65d53c47c24862c5c07b436fe926d59e3a0b2017f35a515e4e  dev/probe/objs/HolePlanarCollar.olean
bd12b66c8cd87628490c506aef3f26ba33ba53568ca339c0b8d7a15b0232342f  dev/probe/objs/HolePlanarFlow.olean
6eb4c46c0b4698b51ce7d5246ce709e73ee4ae4284d863853c996df66dbce18a  dev/probe/objs/HolePlanarFlowLaws.olean
382921d700b00577d1dd36aa1936f97868025867661326ba3b497717749d12b0  dev/probe/objs/HoleProfileLift.olean
8168fcc6c865b434f4b1d6924e0850803b10e9b083841c6665565164ad684b83  dev/probe/objs/HoleRayParam.olean
af2d56a96e71af527dd1f13cff102ecd16f8443f1f690679cb69a57b0149e2e8  dev/probe/objs/HoleRayParamPlaced.olean
70c235c4de8df34ee804d8ca2782ac22e4b4b15e91cbee29b536613dd9613afd  dev/probe/objs/HoleRoundCone.olean
3eefc98bccedb266836529c052d8bce9d15abce24081a9921ed2e592e5b32649  dev/probe/objs/HoleRoundGeometry.olean
f17dba0a070e21c8dc6053e8a2db14ff75b641f8854583b087de1f77d4180af5  dev/probe/objs/HoleStripLocal.olean
2e45c09957433616de36dd15181e5ef6f38897c99c8587f034ab47ef91dcb0b0  dev/probe/objs/HoleTubeGauge.olean
651692b7048ab4c8ec355f2e90a25989cb3b4606fe6e960b2751ed7cf196baba  dev/probe/objs/HoleTubeLift.olean
9dfcf84a56200f49c9cf289624fc97dbcbd26a59fe6b3c5fbe1c2934c657868d  dev/probe/objs/HoleTubeOpen.olean
2369f0d858c2ff1b75c6fd3d17c52fb549ba31a9cccb58e7d48576fd1e3d62f3  dev/probe/objs/HoleTubeStrip.olean
fb477d9b9b3196c751a4802222bdea34d9d5561d262c3cc096614dad8d071410  dev/probe/runs/002-HoleFibreFormula/HoleFibreFormula.lean.txt
58ff9d59349a222316135a4ca464a8b2386f5ed460504e1ce2b5c0f71c002c0a  dev/probe/runs/002-HoleFibreFormula/log.txt
fd95592e15aa624d20bdcd2ca0ab3471d4f358c71d5aa8c058bd6fcbfedaf436  dev/probe/runs/003-HoleFibreFormula/HoleFibreFormula.lean.txt
8a129fdfbac507dd440ecf122f4fb4cc4d19cad3261ce3cf5e7810459182259a  dev/probe/runs/003-HoleFibreFormula/log.txt
782881a471976fb8ee90463dccb87b701a730dc9183ac0aa870735e275c52ca8  dev/probe/runs/004-HoleFibreFormula/HoleFibreFormula.lean.txt
ca7c69bef939ed217d79e78068f5b12ce1d5ccbe970151c179568e9e6940d6fb  dev/probe/runs/004-HoleFibreFormula/log.txt
66f23d4bb7b730d90b3fb4a24a9244f28a0b3e8ee083e614a659f94b710cc1ab  dev/probe/runs/005-HoleFibreObstruction/HoleFibreObstruction.lean.txt
970fc82e9a380bc91e69cbe9c56e93d0c3230fee34cb80d8c8f61a8993963536  dev/probe/runs/005-HoleFibreObstruction/log.txt
cd5f18b58580c5a071cd9422075174fcb7fad2efcf6f144b095980364afe791a  dev/probe/runs/006-HoleFibreFormula/HoleFibreFormula.lean.txt
3e123c2879bc1ae0ae55b227a673df41139f9114f2115c181b526f4cefbf7324  dev/probe/runs/006-HoleFibreFormula/log.txt
4114e3cf276c6c8b58e2ff67acc916da1c637d6190b5cdf6f4c2609ce8acec8d  dev/probe/runs/007-HoleFibreFormula/HoleFibreFormula.lean.txt
6e82cdd38bb90ae1fac54dd19eb127bc8a703050fbc2a27da0da8d43c733a60b  dev/probe/runs/007-HoleFibreFormula/log.txt
472c4e012f1f18201ad356747fd4c33226d6d1b663d9d3f96e58b58022b5122d  dev/probe/runs/008-HoleFibreObstruction/HoleFibreObstruction.lean.txt
779ecbb860e983c13e2d6e26eec25229cf88f2230f649821ce0e9ed7e1066eac  dev/probe/runs/008-HoleFibreObstruction/log.txt
1275fc42a4f9c7c727555ba47c5d89914a057e87f1f1472f3fdf60026fe3a64d  dev/probe/runs/009-HoleFibreObstruction/HoleFibreObstruction.lean.txt
9925c8bdf6cb8c4ca42253193ab55db4ac4403a9b12ae3ce97aed152e4438cab  dev/probe/runs/009-HoleFibreObstruction/log.txt
4d81f0bc888763bf55f5ac1013a63da9b292e3d5c72fb271fd585afe59ec8232  dev/probe/runs/010-HoleFibreFormula/HoleFibreFormula.lean.txt
83734cd91ecbbebddada6654edaaf37c148edb75b88b54d4499bad5f14c7e7da  dev/probe/runs/010-HoleFibreFormula/log.txt
be679faff78b38db43c24111de480645fce057d031b5d26661ad22e5f8cb2dc5  dev/probe/runs/011-HoleFibreObstruction/HoleFibreObstruction.lean.txt
066332ecadcbf952b070bce3d55fd41920cc6a3c8e4f6179fc5f52767339115d  dev/probe/runs/011-HoleFibreObstruction/log.txt
8d1e356e9a930041b78fd14406d9f1364e75d20d85f48e5f52b66583fdf747c4  dev/probe/runs/012-HoleStripLocal/HoleStripLocal.lean.txt
a60dfa2559dedcc91535e0e0a5ab7a9017bc67630d79f3257b5da0bc108d6e5b  dev/probe/runs/012-HoleStripLocal/log.txt
f5e2e5e6c82f1ac9f76ce1a7454a63f76a3f452c0d14ae7125f0860ccf56341c  dev/probe/runs/013-HoleStripLocal/HoleStripLocal.lean.txt
f8562ee412b7df9e4c72e3cb10f0323626ac4c8386509ec70081c6a5cd8fb42f  dev/probe/runs/013-HoleStripLocal/log.txt
d8f4265743410d2abdd62d34721b4121c2ce79865d22c6ce042d19ecef5a6e37  dev/probe/runs/014-HoleTubeLift/HoleTubeLift.lean.txt
3b6588554bf126b042ffde83d37639a59f570042916283c2de9b9a67f2e94f92  dev/probe/runs/014-HoleTubeLift/log.txt
eb6f7f6e5bd71fec535e5c6f803262b6debb1358570707e36eb563a098c10f78  dev/probe/runs/015-HoleStripLocal/HoleStripLocal.lean.txt
b36a2cff5c026b902d67821ed0e2285b37077967c6da4b52aa70e0896e5ad13e  dev/probe/runs/015-HoleStripLocal/log.txt
03eab53e82435edfec0b2795149e8b612f5eb6e2838fab3e4a205b8bab1d0159  dev/probe/runs/016-HoleTubeLift/HoleTubeLift.lean.txt
78b6b4e45d0d4e47696f448be7afcca2f9646687d536d1de1bd34e52a989457f  dev/probe/runs/016-HoleTubeLift/log.txt
0f128b00fddd07456b54c4ec84a154d9ed6e4d524e1f3edfb5e3ced24359d15c  dev/probe/runs/017-HoleTubeLift/HoleTubeLift.lean.txt
5061a4066ef22b043bcf35ddda49f7a39f3c029f2f10cbaeb67807e92202e23c  dev/probe/runs/017-HoleTubeLift/log.txt
b5ea509e87d7f38e7686e162141a6157eb10ee69627f03852ec0f9314e643171  dev/probe/runs/018-HoleTubeLift/HoleTubeLift.lean.txt
4f43c92f91641438038d00a981c9a7c255a7fde7410652f998d0533906dc2787  dev/probe/runs/018-HoleTubeLift/log.txt
5229212936370b1cb96c702cfbbe9f0dca15b3bc05642dd8b6011bd092c8b7b0  dev/probe/runs/019-HoleTubeStrip/HoleTubeStrip.lean.txt
67c2807e0b660154a59403f06e01aa37a7a672cff858a8ae2f5cda0ecdb0d351  dev/probe/runs/019-HoleTubeStrip/log.txt
39de18137b25705a3125ee23b82f82fd095021c2acef2149690a5b7ffa8f545a  dev/probe/runs/020-HoleTubeStrip/HoleTubeStrip.lean.txt
41116521500b08ef622d2fdc329f174067411356671ef6e99a21244185a86c5f  dev/probe/runs/020-HoleTubeStrip/log.txt
d1a4a422192dd6ee2f98dfee32263e290fee256783c9bf0572b4a7889a3e6f06  dev/probe/runs/021-HoleTubeStrip/HoleTubeStrip.lean.txt
5c7ffd6bc21fde227e9a78c778a69d3fa7de96e961f3c1d0a14ac18068be38eb  dev/probe/runs/021-HoleTubeStrip/log.txt
0ce7596246fb921b498d656131f96f68bb534093797a82cdcec946d0c74692f5  dev/probe/runs/022-HoleTubeStrip/HoleTubeStrip.lean.txt
7caf90d7a599dd3b2123775503e9e08bb965884947083612dd89451c34e0b16b  dev/probe/runs/022-HoleTubeStrip/log.txt
c6cff0748df643e95e77007a85a1f22fbdc084e96b5def0a0e6cc1bc1f14a8bf  dev/probe/runs/023-HoleTubeStrip/HoleTubeStrip.lean.txt
938b1b76f30afebc97cc218eba60024f047cee1bdc790b6824d3466d7d105c51  dev/probe/runs/023-HoleTubeStrip/log.txt
731dafda26e8839b7bed63cd2a443012900111fb7150e5b4ee84e1101f29360c  dev/probe/runs/024-HoleRayParam/HoleRayParam.lean.txt
e8f44b58dab89680e5d6181650f07c35c3f9934f7a0bd7175f02933cbd3eb367  dev/probe/runs/024-HoleRayParam/log.txt
a94001a18fd442e1482579ab235eae3826cc2f3064d71737a14e40c0657756ea  dev/probe/runs/025-HoleParamImports/HoleParamImports.lean.txt
3f94812bb7c4dd178383ac420de86f3de76666d367bc740c58100ec8f4af0754  dev/probe/runs/025-HoleParamImports/log.txt
d33a8dc4f111c78185f99f695c24523aa2c0c49ec7369d7a01eec8df63d24ab1  dev/probe/runs/026-HoleBodyCompact/HoleBodyCompact.lean.txt
62b96d9adc423a3226b37b047545d98a77474bf6c2f28aab73908d94a03ca000  dev/probe/runs/026-HoleBodyCompact/log.txt
a1c1d0ead72567b2384742b88616511062a0fc724a3fdaaba6bd4b6fb4788c84  dev/probe/runs/027-HoleBodyCompact/HoleBodyCompact.lean.txt
eee2bffb84462bdc193e5013cde4cc02c595c83b3604173fae62ab338e30ba63  dev/probe/runs/027-HoleBodyCompact/log.txt
d00cb68bff7620ee9ad04ed275bbebd346c66ae2e3564d79dec586d7d1d92034  dev/probe/runs/028-HoleBodyStage/HoleBodyStage.lean.txt
47958a7b671451cadfc0461d21ab148087ea51a24d1696f3532ae2bcf0e326c0  dev/probe/runs/028-HoleBodyStage/log.txt
2e857bd64f3326bfa88db158cf177efce380094bd92ee850a7fa4609b34f4818  dev/probe/runs/029-HoleBodyCompact/HoleBodyCompact.lean.txt
564f2199f7d2f43264da80b9c9664e44fee4dd42a33e217d2ba6990e8333a7e9  dev/probe/runs/029-HoleBodyCompact/log.txt
bcc7799a8ccce5578f681133ce9976bd8d7bb63009a71bbb0cf9987aa51284ac  dev/probe/runs/030-HoleBodyStage/HoleBodyStage.lean.txt
2d8989ea4f1a25fc2014eddb6b53f965164518ceffc8bc6780d1fbe60bc6760c  dev/probe/runs/030-HoleBodyStage/log.txt
067b1e0160fd9bb53da402998799e743d9c37d8092672ffb5cd8f082ea5f89b0  dev/probe/runs/031-HoleBodyCompact/HoleBodyCompact.lean.txt
94c8360f8234ad6dfb166db796dc1021b115da0a8770f76ee662d4f782118a83  dev/probe/runs/031-HoleBodyCompact/log.txt
374f8a7e04cec5f62c3c5ef905b67d4a1a77ac346dfa4e4dbc40fd7d71bf5046  dev/probe/runs/032-HoleRayParam/HoleRayParam.lean.txt
f83a3382fab85d5cf23c04d439f8049b26d308ac16a5bedf5e63da6267ea13b5  dev/probe/runs/032-HoleRayParam/log.txt
89a0d53aff2775f07e82eb0ceaad3a784f431be5c9d4f1d07914ecf71d70646f  dev/probe/runs/033-HoleRayParam/HoleRayParam.lean.txt
0404a005d7ab8055545233dd42585f580fb35c24559510d1ce6c9564e6e2201d  dev/probe/runs/033-HoleRayParam/log.txt
fc75fe77cacb3c437adf40dcf922f3d7b4b015d7d05190f9d05fa2b97b63b14e  dev/probe/runs/034-HoleRayParam/HoleRayParam.lean.txt
732699217eb6f4e7e7911cbbd4babe0a5b64643e08fe08820fb1dc5f99cd449d  dev/probe/runs/034-HoleRayParam/log.txt
ed77afddbb4b31a66a35a32e6dfabd374958bc2d28c5e6e96b1e53b2910141a8  dev/probe/runs/035-HoleChartTransport/HoleChartTransport.lean.txt
eab6874df9e5834ca3d6660c70d9e17612134e97ddab420ee7f46a7620c7f60f  dev/probe/runs/035-HoleChartTransport/log.txt
6ed1edd78d624e7104314d25311d4b8f5c827bf97a22643b61fdca524c54ba7d  dev/probe/runs/036-HoleRayParamPlaced/HoleRayParamPlaced.lean.txt
11ac5e9b9d2fb0d0441ee6ddf9cf7d1e100bfebda200971432622d796535b672  dev/probe/runs/036-HoleRayParamPlaced/log.txt
520e13b4a2aa592f5f307ba4c846694742d850aeea6390cad419dcec7cc50ffc  dev/probe/runs/037-HoleRayParamPlaced/HoleRayParamPlaced.lean.txt
7cedb05c58775859ad469731b880e0f75d292ecbc6ffbe48c36bf3a46f9a7f10  dev/probe/runs/037-HoleRayParamPlaced/log.txt
b06797c8a1f47b68dcb6b326c8358d805e27a38d9668b285be6f6ef43f199f9e  dev/probe/runs/038-HoleBoundaryFibre/HoleBoundaryFibre.lean.txt
9154bf9ef93949069e05b73c13e0bb35fa308031bc62bf8d8df05b72fb931a2d  dev/probe/runs/038-HoleBoundaryFibre/log.txt
0216a1ddd34e166024fe563131bb76b710c21706020ed6d735cb18e27c8713dd  dev/probe/runs/039-HoleBoundaryFibre/HoleBoundaryFibre.lean.txt
334a66d6acc8f06e1ce0838acca17a440fa75a218d2f229314446658b2f9e579  dev/probe/runs/039-HoleBoundaryFibre/log.txt
013c1a9b2537c116552221d9e66ff90322ae311e47bbaecdd56d66af5373e8b3  dev/probe/runs/040-HoleBoundaryFibre/HoleBoundaryFibre.lean.txt
daa15be309ec3fb12788495fdef783a37c0ce39b8879462995576b37ee291cbf  dev/probe/runs/040-HoleBoundaryFibre/log.txt
1a8e11397553964a0b41b74a6444ca3346f77902ece4990c6d20ebfc522bd8f7  dev/probe/runs/041-HoleCoreParam/HoleCoreParam.lean.txt
53ecf87553149613e7a804c5f202f58dafb0875371be6630b9e96c6abeca27ad  dev/probe/runs/041-HoleCoreParam/log.txt
3d03bb565ceea783fbc8b060bdd262b0818cb664ebb955539f669b2d15884261  dev/probe/runs/042-HoleBoundaryFibre/HoleBoundaryFibre.lean.txt
d7c57dea87f6c7f6e265c2e7d2e47d888f80fb1e7c8528a034f1b9f3c21e1373  dev/probe/runs/042-HoleBoundaryFibre/log.txt
2315e87ccf91a9da7313e3f61b9a83474683972a1133ca6c89b203c26b7e4540  dev/probe/runs/043-HoleCoreParam/HoleCoreParam.lean.txt
30acdcd56c651bebf79ea174fc94e531d2daaaa0b6c336f2f85196fe2a4252b6  dev/probe/runs/043-HoleCoreParam/log.txt
e76b83744bb1279b46b68ab79653cd10eda7fd4915504da9c612e8be6f228115  dev/probe/runs/044-HoleRoundGeometry/HoleRoundGeometry.lean.txt
65bddae2978a64c8828beb30c6cade2837868270db0995a2a9761711ec90e15d  dev/probe/runs/044-HoleRoundGeometry/log.txt
8dd09c40331f5ef5dc367c8a240a86a5258132cffbb07dccd271e277153f1b7d  dev/probe/runs/045-HoleRoundGeometry/HoleRoundGeometry.lean.txt
f50540e75e4b979ea95473c8e0fcf01c0ce5767ee9e4c95fbfa66c23261f7509  dev/probe/runs/045-HoleRoundGeometry/log.txt
9eeb99a22341d01b408657b9da016592f20714c0a42bbcbbc84c42967bb504e5  dev/probe/runs/046-HoleRoundCone/HoleRoundCone.lean.txt
47b276fb349dc449fae8b94ebb2f3393c61f7259638e6866740c5bf273db1496  dev/probe/runs/046-HoleRoundCone/log.txt
ac7cc0378a22c92f4b1387666f80a7896535c65a8963a52bbf8640b0d0fe5f04  dev/probe/runs/047-HoleTubeOpen/HoleTubeOpen.lean.txt
354b9af1702c129da4fdaf27ca6a647e4b75ac9ae9afb4342f0550b9aa4a083e  dev/probe/runs/047-HoleTubeOpen/log.txt
abcbc4a41844261c9ae59fd27475843b9f37508707d31bb1e9edf423f907f488  dev/probe/runs/048-HoleTubeOpen/HoleTubeOpen.lean.txt
e46de348f771ba406baaa1bb52e43a3d8957da1a5777adac28f25bcfc7357dbc  dev/probe/runs/048-HoleTubeOpen/log.txt
aeda9ade2313d1244d5f2324f10ea600e3a4b62e02b085f6a94b67b1d4365ae0  dev/probe/runs/049-HoleFibreCoordinates/HoleFibreCoordinates.lean.txt
f56a3f0ec9a8fece1e0366062c870444f5f36e68f3d875582c67bcc4db79531c  dev/probe/runs/049-HoleFibreCoordinates/log.txt
bb4e3951a45b3a36ac16149f155982b7f307cef21362f5d5f5f0e9f66177c7af  dev/probe/runs/050-HoleFibreCoordinates/HoleFibreCoordinates.lean.txt
413c76ee273c76c3ba7f424e73d5e7b12c9e482d4b272cc9904ef30b634b6e14  dev/probe/runs/050-HoleFibreCoordinates/log.txt
5fa2a10a34507fb479f5d7522b9b743596d76adc16e5eebad4f4696a5960139f  dev/probe/runs/051-HoleProfileLift/HoleProfileLift.lean.txt
357bc6a1ec3489c86ba2ada7ad72de1038af664793bc33c8d681ede56726e7bf  dev/probe/runs/051-HoleProfileLift/log.txt
92a94f2f9ea8e034044d23611e569c35c65bfaafa6e5994ac77253a219bf7716  dev/probe/runs/052-HoleProfileLift/HoleProfileLift.lean.txt
fa418d589402b0330e152da636af909e739a08a02388af10176455e597b5de07  dev/probe/runs/052-HoleProfileLift/log.txt
17b704512e28c3b846cf35c6b75df50a00a877cc5a3aff133263a5f96ccef951  dev/probe/runs/053-HolePlanarCollar/HolePlanarCollar.lean.txt
2f39c38b430e319955d2bff9bad084b872faf0e82d9793c6ab4ceb05107695a3  dev/probe/runs/053-HolePlanarCollar/log.txt
9d8493ae6948fb4fd9bfe7cd59d64217019b164445df3aaf8a30e4612b5d5ccf  dev/probe/runs/054-HolePlanarCollar/HolePlanarCollar.lean.txt
e6d03f233109127754b2075e32011406c9d8a807ba7b404998dded4b22707e37  dev/probe/runs/054-HolePlanarCollar/log.txt
bef63c2d125480fe5808e16efa649aaff8f4237cbbb60992340ebaa8c1981d88  dev/probe/runs/055-HoleCollarSides/HoleCollarSides.lean.txt
1182234d20583eafaa095569d93fdc7886969e99101e3831de92d93ad88bca78  dev/probe/runs/055-HoleCollarSides/log.txt
b05489b6d2844b740a3b91b0bf6b9ac70239924d43eec2be13ea777f47743461  dev/probe/runs/056-HolePlanarAnchor/HolePlanarAnchor.lean.txt
0f714a67aee058c547491953ce4cc714cdbe2110b30043dce0481b6615b124ef  dev/probe/runs/056-HolePlanarAnchor/log.txt
e64fb8142f670788babcbc945900c16965e19692b9aab883c814c16703e79018  dev/probe/runs/057-HoleCollarScale/HoleCollarScale.lean.txt
8b44c4eee97556cd7709c648cc98c2de9016d4d484eb3ca842a6b3de117d393b  dev/probe/runs/057-HoleCollarScale/log.txt
fcffacbd0f577ef99b7923827789163e8575d73d53e7b2968476a07d2ec06893  dev/probe/runs/058-HolePlanarAnchor/HolePlanarAnchor.lean.txt
205183268f87ecee82850d6a8e959c977e1af415ae2c080f186ce3b2982585a2  dev/probe/runs/058-HolePlanarAnchor/log.txt
10283c9c723429ca3a2ffff254f67e870a18d8355c3c7b315ae4c25435891c83  dev/probe/runs/059-HoleAnchorProperties/HoleAnchorProperties.lean.txt
1d237ae914b8fe79aef5abe0631bf9cdef3345bbe495e3f8d18095feeaa91b7c  dev/probe/runs/059-HoleAnchorProperties/log.txt
a31362bd98b6a1793abf12accc09806c84a76f99070691bf70b3fa29eb52bff7  dev/probe/runs/060-HolePlanarFlow/HolePlanarFlow.lean.txt
27e6661b9f9b5ff8c865abf54cd9e3341d69d4eb68b26dd6dcbfaa8f7ba7b4f9  dev/probe/runs/060-HolePlanarFlow/log.txt
72864fa09586dbd46d4fe77199744641b23d7bb64398f314fba407127f4953ef  dev/probe/runs/061-HolePlanarFlow/HolePlanarFlow.lean.txt
9c95f497bff0d64f3239a5209fa59fe6745efaae727c9730df4cf7db47356622  dev/probe/runs/061-HolePlanarFlow/log.txt
915e60814f18419274df1be13c73ddc1fae4fc8a68a874a7e93be57e0330175f  dev/probe/runs/062-HolePlanarFlow/HolePlanarFlow.lean.txt
ae5a4a62ec461c0817d686847c65ad501af78ae40829fced97236b9370cb374d  dev/probe/runs/062-HolePlanarFlow/log.txt
924656e99d73840fffa41fc40473de515f0ef1c58c1da7bc746721b718ccb141  dev/probe/runs/063-HolePlanarFlowLaws/HolePlanarFlowLaws.lean.txt
e9e068f688cf66fb1b05cce2352f4e961910483b3b62c192862236eb02f78f71  dev/probe/runs/063-HolePlanarFlowLaws/log.txt
0c0c43b971fcce7aa5e57275cb05b412d2496d78628b105c96e7171e895e86ee  dev/probe/runs/064-HolePlanarFlowLaws/HolePlanarFlowLaws.lean.txt
84b59016e5b311bc514cefc015014f4b283395b4541c34c7653dcd2fda29b6ac  dev/probe/runs/064-HolePlanarFlowLaws/log.txt
c1da0b82978e2773bebe6afb8aeeb0673b103f4431a85545712debac18f888cf  dev/probe/runs/065-HoleBundleGauge/HoleBundleGauge.lean.txt
734040472e38993deefb0e8ab88da569473f995d00eb19ce0f073473d10c3c3b  dev/probe/runs/065-HoleBundleGauge/log.txt
7a11e4f2c9d76bca0eae23fe0698f4ca587410f81a0965ea7cba4fc567cfe0e3  dev/probe/runs/066-HoleBundleFlow/HoleBundleFlow.lean.txt
9fa084c37f427465ef3acc43d88658b367a00f4aeeefb15f51da40ad74ca189f  dev/probe/runs/066-HoleBundleFlow/log.txt
a01c8cb130aae02bc05882d928cdd91d6ad9f68fea5d654ba4fb1fd3c8b5c28f  dev/probe/runs/067-HoleBundleFlow/HoleBundleFlow.lean.txt
2721e1842d1fc199eb9b6eb7214585b15802a6b3577d3dd0a8f9911de63e0dc1  dev/probe/runs/067-HoleBundleFlow/log.txt
9090df809f5c25c07ff0d41ea7949d68c0a61f37d01dff096708a812ab2ff18f  dev/probe/runs/068-HoleBundleCone/HoleBundleCone.lean.txt
87c05a10da5579cc34a768ab74ac55f009ca74485062ccb735af760a4e5d57b7  dev/probe/runs/068-HoleBundleCone/log.txt
6c11fbd6342dd8667415a5c02a350d9ce64359b8efb71480985f2957979a4c4f  dev/probe/runs/069-HoleBundleCone/HoleBundleCone.lean.txt
a9324ebf9cd63eeccef482cdd95228d8f142d1db0ab0b0fc16f1a655640d733a  dev/probe/runs/069-HoleBundleCone/log.txt
aec7ddab54e14fb754f44575c1cf22632475df7b13649816aca037cc61aaa8c1  dev/probe/runs/070-HoleBundleCompact/HoleBundleCompact.lean.txt
fab95e0aa96bcbc2cb926dd901a860d0a104eecd60e771342e7280e1d4cd136a  dev/probe/runs/070-HoleBundleCompact/log.txt
5bf9617c365651db1405498460d7acb667528850cc89cee520147311bde7c775  dev/probe/runs/071-HoleBundleCompact/HoleBundleCompact.lean.txt
4ebb0957cb5eda018526ba01a1d672d0e255c2edbe76045effaa0f99bd982dc6  dev/probe/runs/071-HoleBundleCompact/log.txt
0481d2f51189c049743b10cf4c10fcefba2a0978216645dd371ea7588224c972  dev/probe/runs/072-HoleBundleChart/HoleBundleChart.lean.txt
7bb79a3ea8bb16d54a24b958bf34992979d261fa0426a90e477b8fbfdbc17884  dev/probe/runs/072-HoleBundleChart/log.txt
e42ab41a912adb39ae57789ef60aa17ebc5497321fbbdaa5b51131fb66a20f0d  dev/probe/runs/073-HoleTubeGauge/HoleTubeGauge.lean.txt
95196d0a49fae45de0502556cfb83202f10af6edec43b12197c387a5fac3b974  dev/probe/runs/073-HoleTubeGauge/log.txt
9cdd3d55d35820b842309f839dda221785556c8c72d84aa827988095c8735932  dev/probe/runs/074-HoleTubeGauge/HoleTubeGauge.lean.txt
a09a599598ccac21779bc5d7cd88184aa7ceb0a88df92b7a55a0c1bb7b6da460  dev/probe/runs/074-HoleTubeGauge/log.txt
13b9329b647f1a32b4c75dc00e3133857f8273994b4b4bd5723521228fed54d6  dev/probe/runs/075-HoleTubeRays/HoleTubeRays.lean.txt
438a2f624ece766a6d862d7f693f813fe3894e3128568d0df6f5b77b288eda91  dev/probe/runs/075-HoleTubeRays/log.txt
0c849a5a25f760dee9444656b444682f701c48498e66ad690e9fbdcee14088e7  dev/probe/runs/076-HoleTubeRays/HoleTubeRays.lean.txt
9fe2732f9657e537a7db141b95c70e79d64a3f6816b30362e495de0b93a4b0f9  dev/probe/runs/076-HoleTubeRays/log.txt
c7f3de21e22b1d6ce4a5b74faa3d34fcfced256aa39b25a3b7e78914f551b1c7  dev/probe/runs/077-HoleTubeRays/HoleTubeRays.lean.txt
7cdd9b69a8bbb0b36043fa6ab2ce71b7ba3b4e1cbda84ba5284223bb2e6e0526  dev/probe/runs/077-HoleTubeRays/log.txt
95a546d3dee14e218f23ff54b3d7afa50a82e65e353fa3abfeaa530a9886a343  dev/probe/runs/078-HoleRayCoordinates/HoleRayCoordinates.lean.txt
08a1c9db58dffd8bd1feeb2554b36a6cb5c0e3d176e590d41afa32a7263d0f62  dev/probe/runs/078-HoleRayCoordinates/log.txt
870f1730f162977803703863608e1d03ec63c35286ce83967baa86c72f18ab25  dev/probe/runs/079-HoleRayCoordinates/HoleRayCoordinates.lean.txt
0ed1502c68b9de481a4dc742d68ff2b5917492ec671210489ab5df1465291e2c  dev/probe/runs/079-HoleRayCoordinates/log.txt
bf2451a6b6fd83260746c9ebe8c81a70cb55289679e1cd1230dce25c1903b0a7  dev/probe/runs/080-HoleBundleBody/HoleBundleBody.lean.txt
fea3d86d34b21d40273d638e3349ff3f6653f785e5f6a982298091d9f9b3a040  dev/probe/runs/080-HoleBundleBody/log.txt
c9a4b74c568247e6c84c42a972d2277be4a73e47a5615dd38ddb2c3b92716952  dev/probe/runs/081-HoleRayCoordinates/HoleRayCoordinates.lean.txt
9a517abfb52a57a1aa84a1065b462d3b4bbf4be06e6a6e9cce77a21f58b05ed6  dev/probe/runs/081-HoleRayCoordinates/log.txt
490f6123ebd8eb124a6ab2f7ad0abc96b5c9fa4c140f8ff75b372e6ea42706ea  dev/probe/runs/082-HoleBundleBody/HoleBundleBody.lean.txt
f307b470de0a7c116b01a3da59d016cb5763e4eb870d062baf6baf276ba791ee  dev/probe/runs/082-HoleBundleBody/log.txt
551418d2052f31afcd1a6529c35e6c8059fc853e0ca330b6dcf1e9e56ee7c4fb  dev/probe/runs/083-HoleBundleBody/HoleBundleBody.lean.txt
67464b46ee10ffbe5ac6f6426ac4941547d796fadc84497108c27f81f4158fed  dev/probe/runs/083-HoleBundleBody/log.txt
3c3caf87d768673138ddf20efe4e2055918ebaff4dba084e4273dfc8d93edec0  dev/probe/runs/084-HoleConeAmbient/HoleConeAmbient.lean.txt
111650f0d490ee0fcfb26c231f60017caa01286fb39d036313376be30899f088  dev/probe/runs/084-HoleConeAmbient/log.txt
b073b019838884c4bd0f40abcb1fe039c33cde2d48b8064e91a6743f0782a44c  dev/probe/runs/085-HoleBundleRadial/HoleBundleRadial.lean.txt
4ecf1b6ae61e06cdd05f4f37a0aecbee46209c01d1ff70943f1c40f205a082a6  dev/probe/runs/085-HoleBundleRadial/log.txt
1f150d6d972e58e81c1c9d2b29294d89654c80274edb68a3e7ce266766de7f38  dev/probe/runs/086-HoleConeAmbient/HoleConeAmbient.lean.txt
b8dc1719e35dd1d8c5ca33b3fac2a3911e413248ad504a4850d6299015038e18  dev/probe/runs/086-HoleConeAmbient/log.txt
fc1e75a611da9c9ef8decc487e02fe284f73ef7727912a548e3f9ea2b2737d55  dev/probe/runs/087-HoleBundleRadial/HoleBundleRadial.lean.txt
bc795437b897ab51926411d5b43f516891236a2fdba6f8377a252107aa0942d2  dev/probe/runs/087-HoleBundleRadial/log.txt
5a38aea55a0e09493952426a0f4a1899375a7e10b87aa02fa1e9d6933175cf03  dev/probe/runs/088-HoleRadialHeight/HoleRadialHeight.lean.txt
9c2812e778c54c314278790a2d992be5a0ad0fccb962fbea7b6688ebb0fd774d  dev/probe/runs/088-HoleRadialHeight/log.txt
ed4a1c53e1fb95e831c4f6b8e41d05ea18a25bc139cf5051c833a47d44c636ff  dev/probe/runs/089-HoleBundleRadial/HoleBundleRadial.lean.txt
bb52f86611dd6f1aad7d7b8f2a5f9c9831b960f8cf0fa7bf1b2822834a5dcabf  dev/probe/runs/089-HoleBundleRadial/log.txt
395c864472765bd8975f0753cda7eddd6fb65a8fb79809cc0725511e72d63d96  dev/probe/runs/090-HoleBundleStar/HoleBundleStar.lean.txt
fdb8722a65fbd9d050ed67d6479618179524e2f9c5b337dbe5e6b345c5e50869  dev/probe/runs/090-HoleBundleStar/log.txt
cba50d5ec98f5b8d4f4edfc58d9f08347aff2868109ba6e490db333727dbde07  dev/probe/runs/091-HoleBundleStar/HoleBundleStar.lean.txt
0b78b93b7baf89274937d446e8aabc5c77009091051a88ea14d368402313cb57  dev/probe/runs/091-HoleBundleStar/log.txt
d3e8c32b9e2e75c749e11d911d2101dfb609db33b0e6693847ee47c010bcdf01  dev/probe/runs/092-HoleAmbientConeChart/HoleAmbientConeChart.lean.txt
06af84623b5a3c6f9feaf4c412fee86e306fca4bd76d8b091f92c59cb34abf6a  dev/probe/runs/092-HoleAmbientConeChart/log.txt
d52be8477d367ab4bff41c2bf1facea6b92eaffc6ad0bc2cc5c3db5276152469  dev/probe/runs/093-HoleAmbientConeChart/HoleAmbientConeChart.lean.txt
5b1a854b38f485e2ad2c78809024d2e76a665b37686fbf0e15e005733e77c166  dev/probe/runs/093-HoleAmbientConeChart/log.txt
551a7c448e4220a285ee2af2a1e462698b5f32b819186c99da89b713a464f327  dev/probe/runs/094-HoleStarModel/HoleStarModel.lean.txt
ba4990ab7c3f00165c1fd93c8d0622c07500a8e95a53cf3f35d399d8b8eafb35  dev/probe/runs/094-HoleStarModel/log.txt
d2cb1b4be5e50ad4e37538215e9bd93ef01dd6e28465ca800eaf9916c1f27463  dev/probe/runs/095-HolePlacedSets/HolePlacedSets.lean.txt
255f9276cac8f15d1a1fd330fb8be1caef63f6fc9e75a48d2ef1caab4c3a1f49  dev/probe/runs/095-HolePlacedSets/log.txt
0bea78d1a850e1388f1c71188c5e2d2c06ba53b8a561775a8cab90925edbc249  dev/probe/runs/096-HoleStarModel/HoleStarModel.lean.txt
64044c65ebc36ee8a3c93dbc5f04f95a89e6be727e49088ba5d3164acefc95fa  dev/probe/runs/096-HoleStarModel/log.txt
1322f2d9b6f61d8823338138ac235f3e30a0dcdf3ff84b220b96056b54e5c3c5  dev/probe/runs/097-HoleConeTransport/HoleConeTransport.lean.txt
abeceffb87a4faf8897471377db1d8a7daf8e69fb70a5f55c9c0dcef62aa50bc  dev/probe/runs/097-HoleConeTransport/log.txt
5f8894d2ba6186eb16eac70134de36a580218172b37f15e2ef638e5a6ed2a042  dev/probe/runs/098-HoleFaceExtension/HoleFaceExtension.lean.txt
3ff802858bdda31ccf632828ed1fb21356da6c0b8a6d6539807d54d5ffdee70d  dev/probe/runs/098-HoleFaceExtension/log.txt
cf10d12dd9d80bc6698d56bec96407e7d6f4e5aaf39fd3c6025a3d2553f0eca1  dev/probe/runs/099-HoleMGeometry/HoleMGeometry.lean.txt
3f02b676f677a7c5aead0cd07d2d7bd84787d7579ecef705a6a595db859c7ebb  dev/probe/runs/099-HoleMGeometry/log.txt
8205e22b761290e3abcf3b628977182bda98872597b330b634f4ac090fbbc5b7  dev/probe/runs/100-HoleMGeometry/HoleMGeometry.lean.txt
311ab0f312bd00c0ba52a0a9c24931d333e3407a4b15af11623a745703a500b1  dev/probe/runs/100-HoleMGeometry/log.txt
03639f501bfc43eec4542c239ebba5c000a28210f6eeae03035c00b643671ef3  dev/probe/runs/101-HoleQuotientTools/HoleQuotientTools.lean.txt
7f4913c99540c0e8fd9a7614f60e1a0926d27c081554283bc8cb49dfdad5296e  dev/probe/runs/101-HoleQuotientTools/log.txt
a61de95d806d54c142c399ec26e1da1c2d921fe0077a788b87c7595cd879a434  dev/probe/runs/102-HoleFaceBase/HoleFaceBase.lean.txt
b3cd6d9dfe314957e9bf4aa35ca7e42ef3cfbb34272a0aff499fce8624487e84  dev/probe/runs/102-HoleFaceBase/log.txt
3ac1a6fb1e004d48ab3d35017d0cb3ce1e7ad88987dcf001a39137f6a976e70e  dev/probe/runs/103-HolePolarLaws/HolePolarLaws.lean.txt
66613b0a373b5aa9b5851efe7bbefb1c572bb66d119c733ddef3564976a6b634  dev/probe/runs/103-HolePolarLaws/log.txt
a200ee7606f34096499719cc3c5c6c2e326dfe0f71dddb8bac7744e8da268693  dev/probe/runs/104-HoleFaceBase/HoleFaceBase.lean.txt
529ec34f0e353ac28a1be04be5f7754423144e0caf9022dd92a9c6a7bc28ab08  dev/probe/runs/104-HoleFaceBase/log.txt
0195da89432810364ad284103204341da5e41df30f24ad8f0ae939d3ef5a2a1c  dev/probe/runs/105-HoleSmallLevel/HoleSmallLevel.lean.txt
2a6cd3b0d594ec43b26e1dae05e98cc86250894594445a1eac274b1a0cd3507e  dev/probe/runs/105-HoleSmallLevel/log.txt
019d8c873d48406a6cbcfdade56eda9a6e64ab2494fec4cb16946af0f3442646  dev/probe/runs/106-HoleFaceBase/HoleFaceBase.lean.txt
5f270d73c58ef989415273af49a1dd4234531cfdb2ba305087cf30b7d4382fda  dev/probe/runs/106-HoleFaceBase/log.txt
0195da89432810364ad284103204341da5e41df30f24ad8f0ae939d3ef5a2a1c  dev/probe/runs/107-HoleSmallLevel/HoleSmallLevel.lean.txt
9bea0830bd651f0939d1b2372146efe3e408032abdb1daba8d6d45cbc0df0756  dev/probe/runs/107-HoleSmallLevel/log.txt
ced7dc56e63a26cab43b95218c97091e8f10eefaac9cf85ed9068b09e7c9b8e7  dev/probe/runs/108-HoleFibreRadius/HoleFibreRadius.lean.txt
ac6f0ffcff3a765060a909906e20b593e12edd5c5ff5232ffd6d7b1a34d59528  dev/probe/runs/108-HoleFibreRadius/log.txt
fd9494b1cfea1fcf33e46386ffd11162d7f081e42dc5ca8359c35a3b31dcf199  dev/probe/runs/109-HoleDirectionRel/HoleDirectionRel.lean.txt
5abe7d1aef9c7e85b9bdab6d439e1ec01bf0b28735ab21c6a83f1e48da9de1b3  dev/probe/runs/109-HoleDirectionRel/log.txt
b653b9c4ac841a36b65b6ec1d724023ae44f848264d7a223f6c8e9cb9da2f07c  dev/probe/runs/110-HoleCompactFactor/HoleCompactFactor.lean.txt
4b7d944511e2bd6c673bb56a7ec220f6fc82035ccf0227fd86c976f46e416bb7  dev/probe/runs/110-HoleCompactFactor/log.txt
f5b2c02a21e3c41cc7bb1f56bde0377d11a6d98415a65962074f199210eb7020  dev/probe/runs/111-HoleFibreRadius/HoleFibreRadius.lean.txt
99bcbc36ba2e0f92e884cfd192927852293211a46f87f58a67ed47b348ea284e  dev/probe/runs/111-HoleFibreRadius/log.txt
6b08f193828c8841d2a1710752e5bea71d2292eae0433121f3ed1cbbb44df2ee  dev/probe/runs/112-HoleCompactFactor/HoleCompactFactor.lean.txt
35d0c5586193bdff8d832c8e2ceb6d63e229dc9e37c8911aeb154f5602de1c95  dev/probe/runs/112-HoleCompactFactor/log.txt
5ee74aa177d27f2ee8419000b8d8e128b0c6247c4c18c464f1ef8e3dbf14c0ae  dev/probe/runs/113-HoleQuotientBase/HoleQuotientBase.lean.txt
24eb7063ae5ad98e0924526560b4cec970cd5616b5321cdc79e16c739c0f3584  dev/probe/runs/113-HoleQuotientBase/log.txt
1b4691142bb5ab211fe42e216102aee384f5fa5a6d4f5ecdb38fad09ff06bab9  dev/probe/runs/114-HoleCompactFactor/HoleCompactFactor.lean.txt
64d69b3da07b92e8f186732a545df5cb28206e7ece295a945ad7b93899d41756  dev/probe/runs/114-HoleCompactFactor/log.txt
7a5c925a8812aee0891d05b3efe7f17285db6be62d7c96a53734a1ad5b762a80  dev/probe/runs/115-HoleQuotientBase/HoleQuotientBase.lean.txt
acef36d23026b2d3d93d9b4b5ee3be139d231c85687c7a3068ec5892e291c1d1  dev/probe/runs/115-HoleQuotientBase/log.txt
78952eea3ba6e4e95758cd53f82883fa15c1a2825487b1b804264954cda34284  dev/probe/runs/116-HoleStarResolution/HoleStarResolution.lean.txt
ff298326c915c5587ea3a487da7a5aeb87fd943ded96aa7e85e9657cd9ad1219  dev/probe/runs/116-HoleStarResolution/log.txt
9e2008aef4dd1c182ae98b14bc6cb5e280bbcd312da69cfe8cfef25ccda0f77e  dev/probe/runs/117-HoleChartRadius/HoleChartRadius.lean.txt
766cc2ed94a2c73b38a2f21b0cf13585f3b04f7a759bb07147e096e199d5e5f4  dev/probe/runs/117-HoleChartRadius/log.txt
1b8f1cf8e680d968d08b666e8b497b75a4f1a368d433dafdb777f8256e5559e3  dev/probe/runs/118-HoleModelOpenStar/HoleModelOpenStar.lean.txt
2ebfe188f6e305858febcf518692aa8f5b7fcdcfee41fad280f9fcf4d9d14c17  dev/probe/runs/118-HoleModelOpenStar/log.txt
130782992d5322aed839b0592497fdc56fd0c04fa4c42e52d957c9520dcb1c0f  dev/probe/runs/119-HoleModRadius/HoleModRadius.lean.txt
70ba63c77adaddbfd8a68ef864c5fe2824bccbe835a2d48d090b296c82ab414d  dev/probe/runs/119-HoleModRadius/log.txt
cfdd392aec5526684fdac8f4f7177d5b068cb63370676ebeb4ca4b598b7ac29e  dev/probe/runs/120-HoleStarValue/HoleStarValue.lean.txt
9982fe802ddadb4c146dac7abf24da119f6ad18317e558be1bf313dc3261a6e4  dev/probe/runs/120-HoleStarValue/log.txt
7cc394da2e3ef239ba40fa58ca074b1822d8dbf8a6f006e9a2501ce8eeb1f1a9  dev/probe/runs/121-HoleApex/HoleApex.lean.txt
33806908ae7f66917b4fe4ed10394c00c2848d434060287dfc8e7224655d9dc9  dev/probe/runs/121-HoleApex/log.txt
5044352bb31b71f011fb8012b90457ec8c99001df214e1448afb37010b79fd11  dev/probe/runs/122-HoleStarMap/HoleStarMap.lean.txt
de62bd44f462a3d551a211a323707e600daf352a0d2660f4a3387931f9394138  dev/probe/runs/122-HoleStarMap/log.txt
93f191bb76fab32c0c888b792a03e42b36eb1efa8d37d5e3314b73439d49320a  dev/probe/runs/123-HoleStarSaturated/HoleStarSaturated.lean.txt
15591d11d329bdf37819fe475bcebf3500bb42dbeae0c295851bf5709f50e9cc  dev/probe/runs/123-HoleStarSaturated/log.txt
6272dd8e01b936507d93014467e69ad1368d70f9f2b3f2a47280b35d097fcb48  dev/probe/runs/124-HoleStarOpenImage/HoleStarOpenImage.lean.txt
88c4b7e6bb4c98c94e1d7450827085036456f70b91f58222e6742fc5af16071b  dev/probe/runs/124-HoleStarOpenImage/log.txt
2d5ff012b1c9d3b6d8875796fdb7e30c57a34e2b37a9e51b3e05a9b540a39262  dev/probe/runs/125-HoleStarHoleImage/HoleStarHoleImage.lean.txt
a18e0990396654e31c22ece5501113bf81c18c11d310d664b7c7e0b99b08555a  dev/probe/runs/125-HoleStarHoleImage/log.txt
400882cc9c1145b073306f7fbd978312bdde125e2f6bd7f4d4baef85b6a41adf  dev/probe/runs/126-HoleStarOpenImage/HoleStarOpenImage.lean.txt
020daf5354333a3a332a2ac1864569004da9df0c80efd1bd07ef6f9fef27d60f  dev/probe/runs/126-HoleStarOpenImage/log.txt
f6f76d7a20924f353b6278acc72a8b458af7c289ed521331d2f96c1de13fc58a  dev/probe/runs/127-HoleConeChartAssembly/HoleConeChartAssembly.lean.txt
9c1385c5011c22e6db4337f1b6ef909f5a2c26b68841ddbf3a2299c0c3b90278  dev/probe/runs/127-HoleConeChartAssembly/log.txt
0894da83e8525e857b39434ef6152ec228bc961fb4e7f9a1e057a62d13a9cdca  dev/probe/runs/128-IdealHoleM/IdealHoleM.lean.txt
802ec0bc37f7c61e2ee915ad57ae53b24da648c274f94cf9adf7d87c1c9c6646  dev/probe/runs/128-IdealHoleM/log.txt
84ad7f56f038d946bb5a52d728353e8adc86b8630a62d099c49144eb4df45e70  dev/probe/runs/129-IdealHoleM/IdealHoleM.lean.txt
ce0c053045c649faa2c009530471b5ad98eff30340a51ebb2933a7c2ed4bfbd4  dev/probe/runs/129-IdealHoleM/log.txt
033e7e7b934481647d50984936b87897d47dd309fa7e5a6ad37456c877012412  dev/refresh_inventory.py
e2a8cb204ed97d9d127f02d8dcad628ddbc866388e53baa2ab2656de84e8429c  dev/verify_delivery.py
216f7013c49db54b6122d396af3966efd91f5376a1370543c383f608a3fa615f  objects/AuditHoleConeAmbient.olean
11c65d53f90ee97afba507958a7237057a27a92cfbe3118ac1572ab1c5d08398  objects/AuditHoleFibre.olean
def8ce2087bdcf89b7f17f5360728f9d0615f4d7178888c3a341c4698f0459cc  objects/AuditHoleM3Ingredients.olean
9d38dd623024eded982c531fdab858de24eb72cf486dd8c284eda895e0ce2bdc  objects/AuditHoleRayParam.olean
c34cbe1a5778263a540ad0c5272ddcaf526cfa02ceae52fbeb1373e24a36eb55  objects/AuditIdealHoleM.olean
cc61f5d8c84d9e1c5dee76285dac184b5a16c0dc629d9a9b89db7e470244c1e7  objects/HoleAmbientConeChart.olean
751758eb838d650791088b692a9b4a04f0b0487c2480d80d56e3baedd10e8251  objects/HoleAnchorProperties.olean
d49cc963290b2aa193152f03935a15328ba22ffe1ea05aa2a945eb462c4ec0e1  objects/HoleApex.olean
69410238e2694f9626e42751120ef994cc052eb6caf382935ff8ad92fa50bb82  objects/HoleBodyCompact.olean
0f005f521d2f7fa2682c95f54cfcf4e1931f96850f66a82ed86b73f649795ebe  objects/HoleBoundaryFibre.olean
b761b7ccb5c2c7153ebc3ef44ee64f4186b7a6a706297f93a19d50c636aaeb8a  objects/HoleBundleBody.olean
08df30293d5c843944d6afc57e9a7e8249f8482482df2d143b76cae88e2251ed  objects/HoleBundleChart.olean
ed47fdae5d19250fb857349fd67dcb2687c89256de6f4fc716c4788bcdda8958  objects/HoleBundleCompact.olean
769a88fa572d0b152fc77aa26cab9f550d194d5822ae301c2192f4a45405ee42  objects/HoleBundleCone.olean
b0031c7c219c9ecbf464cad68221688bbc145b4696b5eace46e5e659490319ce  objects/HoleBundleFlow.olean
c29ecf35e1a8be4776c59b56ca80ea2e3f68e8f006f6b6c8cd45cff9dd207697  objects/HoleBundleGauge.olean
5747cdb03a5b80820ba6aacebaec28cc26e025878a77fad83495cbdd5b4ac2f1  objects/HoleBundleRadial.olean
58702980eabf1d49f9c7341e013f7042e383ad80e8b2fdc7443373d1e154dbd1  objects/HoleBundleStar.olean
41671269c010c7a88bc5f1483432d9958c31fac7d88925d4d0e79793b853a37a  objects/HoleChartRadius.olean
bfc7001116ef47192b872c206f8333a7d0ea70f873361f0fd83eb9999843c36d  objects/HoleChartTransport.olean
6d2f7ca5633c408020bb5049c88f0fc503112f170909bc979234bc2327b32748  objects/HoleCollarScale.olean
085baf448edefe3704807a5688c44b04b96c1bd51ca54c63f5e81c13ebbb39d3  objects/HoleCollarSides.olean
268f82dd90b69406aa3a35dccca699043a12f7bfa7c0174a473f1612034aada0  objects/HoleCompactFactor.olean
22e8226e97f10c739ae2fd3948521fdcc161f90af0ad37eb2e727382d249fe72  objects/HoleConeAmbient.olean
05e9975cd36b8ca75dff9f1ca4ba97d6526ff68fe330067c1e05c65083e93fe4  objects/HoleConeChartAssembly.olean
70925d02619f8566a30361084454f9cfe1cf837a7613dd8dad6a354665b94d25  objects/HoleConeTransport.olean
139353f7cf6b22a4905a57a94c3d5f2835f298479584935e7b57ecf43c1da547  objects/HoleCoreParam.olean
0f90273c9a1be4381869c57568d42e4e37e9e7d43b8228ca2ebb7f355e6c08a7  objects/HoleDirectionRel.olean
80e5f4d34e74058692e174104465afabf5c1e55b8655906bdd3b69ff10f8b4cb  objects/HoleFaceBase.olean
85878e2519448a9e4097c5dd8a3330ad0c7079a42271bdb268c4e80b7e3ff17d  objects/HoleFaceExtension.olean
729b440fc84c86cedf2b24d25e99eaf318273108d60b77e28b5731925ff6f568  objects/HoleFibreCoordinates.olean
833374b846eccbd55dfdd78373fa861f7bbcd23c74ad2c5fb4d9df8a335988ca  objects/HoleFibreFormula.olean
51f6e95d8e58aee9a9863625505ea94a7f291b338a111e8a1e20d1becf8e1aa5  objects/HoleFibreObstruction.olean
63753afd52396f8e196121a3d6c7e5db67f42c9f1c1b6614645288d0a95f5365  objects/HoleFibreRadius.olean
8511eaf6867dd326d1d7543cd042d4600a942d5562bc5f5c30f3f15f90e4d7ac  objects/HoleMGeometry.olean
71e889c825b340ba75a9dfe888b882d7112e6a4f9a7d53d32efd8c363cd177cf  objects/HoleModRadius.olean
59dd3bb05bbd38faef02a69665b5195625a92131aa0fda6968fbb77fb2fd2291  objects/HoleModelOpenStar.olean
8cff08be0a89dc7b9d77776fa2ac756dd6c7063e431f9c385c20455c831da8bf  objects/HolePlacedSets.olean
acf0f69928923ca0640e5bf49e32d3983ed995cebf85f9052fad73edac55b4d0  objects/HolePlanarAnchor.olean
65259ec4b284bc65d53c47c24862c5c07b436fe926d59e3a0b2017f35a515e4e  objects/HolePlanarCollar.olean
bd12b66c8cd87628490c506aef3f26ba33ba53568ca339c0b8d7a15b0232342f  objects/HolePlanarFlow.olean
6eb4c46c0b4698b51ce7d5246ce709e73ee4ae4284d863853c996df66dbce18a  objects/HolePlanarFlowLaws.olean
e4022cbd59eb95033f603d0d2aab301f83715ff9072a1f309c7c76958f17acaa  objects/HolePolarLaws.olean
382921d700b00577d1dd36aa1936f97868025867661326ba3b497717749d12b0  objects/HoleProfileLift.olean
ce8739b4faf1b1cc475d220b2585be2ac1cafbf75d5e194ae6b90d6b430c0169  objects/HoleQuotientBase.olean
33469557c8000906838b736470b1a55aabd3459fd01b74419d10a137e34e738a  objects/HoleQuotientTools.olean
bcee27e4f1b72a0a325d5e243c8b58af263dd019eb7c96493b0b1d80de7be5a7  objects/HoleRadialHeight.olean
295922a99255efc0322c1d4a2a0b531ed0285029b4f153f6833ceceb0bbe6834  objects/HoleRayCoordinates.olean
8168fcc6c865b434f4b1d6924e0850803b10e9b083841c6665565164ad684b83  objects/HoleRayParam.olean
af2d56a96e71af527dd1f13cff102ecd16f8443f1f690679cb69a57b0149e2e8  objects/HoleRayParamPlaced.olean
70c235c4de8df34ee804d8ca2782ac22e4b4b15e91cbee29b536613dd9613afd  objects/HoleRoundCone.olean
15daf8c5a0789a36c578ea85f69999bdf0a2cf3b617848edc17d56a447bcd3b8  objects/HoleRoundGeometry.olean
8314c339405bc17a25e16d98abcedeab4b294d0e418dab7885f5d2eba9e2201c  objects/HoleSmallLevel.olean
da77966062f8aef304b4cd83b22b6ff950c44fe32391000116b032e9acdaddc5  objects/HoleStarHoleImage.olean
404c52c0486c8b5379a444a9b0ce889a0a05d5ae7c562934b2d6a2ce5b577175  objects/HoleStarMap.olean
ae533de132aae5fd9cbc124d2c2968218a8dc8c705dcaa011610b28883285f85  objects/HoleStarModel.olean
28695c2280f8464a815165db0dbc1d096e9fabdf38f93c7583686f4d962ab9a9  objects/HoleStarOpenImage.olean
838922e53ec0d3c60021d38661af7179fb7b33832e5455cd792019f9637b36bd  objects/HoleStarResolution.olean
1f04d89abcf0111ebd1d45b83099abaa1b09535c967c36439c48b24879938244  objects/HoleStarSaturated.olean
2100dfefce55698ef9100c0f31260c888f83581856e11b7e76c7b175b4905824  objects/HoleStarValue.olean
f17dba0a070e21c8dc6053e8a2db14ff75b641f8854583b087de1f77d4180af5  objects/HoleStripLocal.olean
2e45c09957433616de36dd15181e5ef6f38897c99c8587f034ab47ef91dcb0b0  objects/HoleTubeGauge.olean
651692b7048ab4c8ec355f2e90a25989cb3b4606fe6e960b2751ed7cf196baba  objects/HoleTubeLift.olean
9dfcf84a56200f49c9cf289624fc97dbcbd26a59fe6b3c5fbe1c2934c657868d  objects/HoleTubeOpen.olean
6300829fd4378f56c9a6679aa36ee2ff3525ca6a85ebc6b473e122ad2c4b3fca  objects/HoleTubeRays.olean
2369f0d858c2ff1b75c6fd3d17c52fb549ba31a9cccb58e7d48576fd1e3d62f3  objects/HoleTubeStrip.olean
6d6362f4763b93966a3fc0f03abaaa2d169c501c1262854eb31d2ddd578fc133  objects/IdealHoleM.olean
9b6907fe4fe8ca6fa5b33bc88ebcd62a7669f95fa801bc8ee21a9bbf907f1683  source/AuditHoleConeAmbient.lean
35e136a79903e8b1f5841976abb1a344ff6c160aceb9f770519aec147bf7aee1  source/AuditHoleFibre.lean
656502aae36b307f1ea2745cf6494a652dc7f4c7a73f17ea34f7860008db7d0e  source/AuditHoleM3Ingredients.lean
2e6bca01a380bde4d74df6dc41887cb0f7f92b9a1e032cef9d54da75a05c64de  source/AuditHoleRayParam.lean
21366bf90cf496f3bac68f68e9926b545ea734b6382dcdf61c49d7108127e58e  source/AuditIdealHoleM.lean
d52be8477d367ab4bff41c2bf1facea6b92eaffc6ad0bc2cc5c3db5276152469  source/HoleAmbientConeChart.lean
10283c9c723429ca3a2ffff254f67e870a18d8355c3c7b315ae4c25435891c83  source/HoleAnchorProperties.lean
7cc394da2e3ef239ba40fa58ca074b1822d8dbf8a6f006e9a2501ce8eeb1f1a9  source/HoleApex.lean
067b1e0160fd9bb53da402998799e743d9c37d8092672ffb5cd8f082ea5f89b0  source/HoleBodyCompact.lean
3d03bb565ceea783fbc8b060bdd262b0818cb664ebb955539f669b2d15884261  source/HoleBoundaryFibre.lean
551418d2052f31afcd1a6529c35e6c8059fc853e0ca330b6dcf1e9e56ee7c4fb  source/HoleBundleBody.lean
0481d2f51189c049743b10cf4c10fcefba2a0978216645dd371ea7588224c972  source/HoleBundleChart.lean
5bf9617c365651db1405498460d7acb667528850cc89cee520147311bde7c775  source/HoleBundleCompact.lean
6c11fbd6342dd8667415a5c02a350d9ce64359b8efb71480985f2957979a4c4f  source/HoleBundleCone.lean
a01c8cb130aae02bc05882d928cdd91d6ad9f68fea5d654ba4fb1fd3c8b5c28f  source/HoleBundleFlow.lean
c1da0b82978e2773bebe6afb8aeeb0673b103f4431a85545712debac18f888cf  source/HoleBundleGauge.lean
ed4a1c53e1fb95e831c4f6b8e41d05ea18a25bc139cf5051c833a47d44c636ff  source/HoleBundleRadial.lean
cba50d5ec98f5b8d4f4edfc58d9f08347aff2868109ba6e490db333727dbde07  source/HoleBundleStar.lean
9e2008aef4dd1c182ae98b14bc6cb5e280bbcd312da69cfe8cfef25ccda0f77e  source/HoleChartRadius.lean
ed77afddbb4b31a66a35a32e6dfabd374958bc2d28c5e6e96b1e53b2910141a8  source/HoleChartTransport.lean
e64fb8142f670788babcbc945900c16965e19692b9aab883c814c16703e79018  source/HoleCollarScale.lean
bef63c2d125480fe5808e16efa649aaff8f4237cbbb60992340ebaa8c1981d88  source/HoleCollarSides.lean
1b4691142bb5ab211fe42e216102aee384f5fa5a6d4f5ecdb38fad09ff06bab9  source/HoleCompactFactor.lean
1f150d6d972e58e81c1c9d2b29294d89654c80274edb68a3e7ce266766de7f38  source/HoleConeAmbient.lean
f6f76d7a20924f353b6278acc72a8b458af7c289ed521331d2f96c1de13fc58a  source/HoleConeChartAssembly.lean
1322f2d9b6f61d8823338138ac235f3e30a0dcdf3ff84b220b96056b54e5c3c5  source/HoleConeTransport.lean
2315e87ccf91a9da7313e3f61b9a83474683972a1133ca6c89b203c26b7e4540  source/HoleCoreParam.lean
fd9494b1cfea1fcf33e46386ffd11162d7f081e42dc5ca8359c35a3b31dcf199  source/HoleDirectionRel.lean
019d8c873d48406a6cbcfdade56eda9a6e64ab2494fec4cb16946af0f3442646  source/HoleFaceBase.lean
5f8894d2ba6186eb16eac70134de36a580218172b37f15e2ef638e5a6ed2a042  source/HoleFaceExtension.lean
bb4e3951a45b3a36ac16149f155982b7f307cef21362f5d5f5f0e9f66177c7af  source/HoleFibreCoordinates.lean
4d81f0bc888763bf55f5ac1013a63da9b292e3d5c72fb271fd585afe59ec8232  source/HoleFibreFormula.lean
be679faff78b38db43c24111de480645fce057d031b5d26661ad22e5f8cb2dc5  source/HoleFibreObstruction.lean
f5b2c02a21e3c41cc7bb1f56bde0377d11a6d98415a65962074f199210eb7020  source/HoleFibreRadius.lean
8205e22b761290e3abcf3b628977182bda98872597b330b634f4ac090fbbc5b7  source/HoleMGeometry.lean
130782992d5322aed839b0592497fdc56fd0c04fa4c42e52d957c9520dcb1c0f  source/HoleModRadius.lean
1b8f1cf8e680d968d08b666e8b497b75a4f1a368d433dafdb777f8256e5559e3  source/HoleModelOpenStar.lean
d2cb1b4be5e50ad4e37538215e9bd93ef01dd6e28465ca800eaf9916c1f27463  source/HolePlacedSets.lean
fcffacbd0f577ef99b7923827789163e8575d73d53e7b2968476a07d2ec06893  source/HolePlanarAnchor.lean
9d8493ae6948fb4fd9bfe7cd59d64217019b164445df3aaf8a30e4612b5d5ccf  source/HolePlanarCollar.lean
915e60814f18419274df1be13c73ddc1fae4fc8a68a874a7e93be57e0330175f  source/HolePlanarFlow.lean
0c0c43b971fcce7aa5e57275cb05b412d2496d78628b105c96e7171e895e86ee  source/HolePlanarFlowLaws.lean
3ac1a6fb1e004d48ab3d35017d0cb3ce1e7ad88987dcf001a39137f6a976e70e  source/HolePolarLaws.lean
92a94f2f9ea8e034044d23611e569c35c65bfaafa6e5994ac77253a219bf7716  source/HoleProfileLift.lean
7a5c925a8812aee0891d05b3efe7f17285db6be62d7c96a53734a1ad5b762a80  source/HoleQuotientBase.lean
03639f501bfc43eec4542c239ebba5c000a28210f6eeae03035c00b643671ef3  source/HoleQuotientTools.lean
5a38aea55a0e09493952426a0f4a1899375a7e10b87aa02fa1e9d6933175cf03  source/HoleRadialHeight.lean
c9a4b74c568247e6c84c42a972d2277be4a73e47a5615dd38ddb2c3b92716952  source/HoleRayCoordinates.lean
fc75fe77cacb3c437adf40dcf922f3d7b4b015d7d05190f9d05fa2b97b63b14e  source/HoleRayParam.lean
520e13b4a2aa592f5f307ba4c846694742d850aeea6390cad419dcec7cc50ffc  source/HoleRayParamPlaced.lean
9eeb99a22341d01b408657b9da016592f20714c0a42bbcbbc84c42967bb504e5  source/HoleRoundCone.lean
8dd09c40331f5ef5dc367c8a240a86a5258132cffbb07dccd271e277153f1b7d  source/HoleRoundGeometry.lean
0195da89432810364ad284103204341da5e41df30f24ad8f0ae939d3ef5a2a1c  source/HoleSmallLevel.lean
2d5ff012b1c9d3b6d8875796fdb7e30c57a34e2b37a9e51b3e05a9b540a39262  source/HoleStarHoleImage.lean
5044352bb31b71f011fb8012b90457ec8c99001df214e1448afb37010b79fd11  source/HoleStarMap.lean
0bea78d1a850e1388f1c71188c5e2d2c06ba53b8a561775a8cab90925edbc249  source/HoleStarModel.lean
400882cc9c1145b073306f7fbd978312bdde125e2f6bd7f4d4baef85b6a41adf  source/HoleStarOpenImage.lean
78952eea3ba6e4e95758cd53f82883fa15c1a2825487b1b804264954cda34284  source/HoleStarResolution.lean
93f191bb76fab32c0c888b792a03e42b36eb1efa8d37d5e3314b73439d49320a  source/HoleStarSaturated.lean
cfdd392aec5526684fdac8f4f7177d5b068cb63370676ebeb4ca4b598b7ac29e  source/HoleStarValue.lean
eb6f7f6e5bd71fec535e5c6f803262b6debb1358570707e36eb563a098c10f78  source/HoleStripLocal.lean
9cdd3d55d35820b842309f839dda221785556c8c72d84aa827988095c8735932  source/HoleTubeGauge.lean
b5ea509e87d7f38e7686e162141a6157eb10ee69627f03852ec0f9314e643171  source/HoleTubeLift.lean
abcbc4a41844261c9ae59fd27475843b9f37508707d31bb1e9edf423f907f488  source/HoleTubeOpen.lean
c7f3de21e22b1d6ce4a5b74faa3d34fcfced256aa39b25a3b7e78914f551b1c7  source/HoleTubeRays.lean
c6cff0748df643e95e77007a85a1f22fbdc084e96b5def0a0e6cc1bc1f14a8bf  source/HoleTubeStrip.lean
84ad7f56f038d946bb5a52d728353e8adc86b8630a62d099c49144eb4df45e70  source/IdealHoleM.lean
```
