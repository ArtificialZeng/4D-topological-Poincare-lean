# HANDOFF — LEAD-CX-HOLE-M, follow-up 1 checkpoint

**Status: PARTIAL. Last finished milestone: revised M2.**
M1 was explicitly accepted by the lead on 2026-11-11. Revised M2 supplies the
actual ambient open neighbourhood and the boundary-normal-plane compatibility.
M3 and M4 are unfinished. `idealHoleMTarget`, Step 3 and the original theorem
remain UNPROVED. No frozen statement has changed.

## Exact delivered scope

- `HoleCoreParam.core_neighbourhood`: from the original disk-family hypotheses
  and `p ∈ P e`, an open strip chart containing the actual placed disk and closed
  hole, with the entire image inside `coreU`. The map is exactly
  `lift4 (placeMap q st) ∘ stripMap (H e p)` for `p = q ++ [st]`.
- `placed_image_liftedCompact`: the compact image is exactly disk union hole.
- `tubeStrip` continuously parametrizes the whole October tube of radius <3,
  at all heights, and composes with `stripMap` to the exact tube point.
- `tubeStrip_boundary`: on the boundary of the disk the tube fibres are exactly
  straight strip normal fibres, with the correct negative normal coefficient,
  for all offsets lying in the tube source and all heights. This consumes M1.
- `AuditHoleRayParam-001`: all 131 own mathematical constants (private/generated
  included, all 11 mathematical modules) safe on propext/Classical.choice/Quot.sound.

Guidance adjustment: M2 is the open neighbourhood and common coordinate system;
the global disk retraction, planar collar/radial injectivity and compact-base
cone structure are M3. No radius, compact base, normalized face-ray property or
quotient star-like chart has yet been proved. This checkpoint is not (M).

## Current work and precise missing statement

Continue M3: construct compact-base cone coordinates on this neighbourhood
minus the disk, agreeing exactly with `holeRay` on the face cones, with radius
approaching zero exactly towards the disk, and express the hole as a closed
star with an upper semicontinuous radius. The strip neighbourhood and normal
boundary agreement are available. Still needed is a disk retraction/collar
construction that turns the tube homotheties into the radial coordinate.

M4 then needs the quotient base, the induced cone map, the compact-star/open-star
openness argument and the exact frozen type audit. No `IdealHoleM` or
`AuditIdealHoleM` has been created.

Route used for M2: lift a homotopy in the angle covering from the edge longitude
to the tube, obtaining a continuous real angular lift. Glue the compact lifted
tube box and planar disk; disk-height hatch separation proves their mixed
injectivity. Mathlib's compact-neighbourhood injectivity lemma gives an open
embedding. Transport through the last-step open chart and restrict to coreU.
The boundary fibre identities identify the lift with the prescribed strip plane.
The historical all-r hook obstruction remains unchanged and is not a blocker.

## Official exits

- `build/AuditHoleFibre-001.json`: exit **0**.
- `build/AuditHoleRayParam-001.json`: exit **0**.
- `build/HoleBodyCompact-001.json`: exit **0**.
- `build/HoleBoundaryFibre-001.json`: exit **0**.
- `build/HoleChartTransport-001.json`: exit **0**.
- `build/HoleCoreParam-001.json`: exit **0**.
- `build/HoleFibreFormula-001.json`: exit **0**.
- `build/HoleFibreObstruction-001.json`: exit **0**.
- `build/HoleRayParam-001.json`: exit **0**.
- `build/HoleRayParamPlaced-001.json`: exit **0**.
- `build/HoleStripLocal-001.json`: exit **0**.
- `build/HoleTubeLift-001.json`: exit **0**.
- `build/HoleTubeStrip-001.json`: exit **0**.

## Failed-compile counts

All official failure counts are 0. Failed probes by module (including terminated probes):

- `HoleBodyCompact`: 3 failed probes.
- `HoleBodyStage`: 1 failed probes.
- `HoleBoundaryFibre`: 2 failed probes.
- `HoleCoreParam`: 1 failed probes.
- `HoleFibreFormula`: 4 failed probes.
- `HoleFibreObstruction`: 2 failed probes.
- `HoleRayParam`: 3 failed probes.
- `HoleRayParamPlaced`: 1 failed probes.
- `HoleStripLocal`: 2 failed probes.
- `HoleTubeLift`: 3 failed probes.
- `HoleTubeStrip`: 3 failed probes.

No module is at its failure limit. Probe 024 was killed by the 240 s watchdog;
BodyCompact 026 and 027 were manually terminated during diagnosis. Changes and
splitting followed every kill. Final BodyCompact probe 031 and every official
attempt passed. The error was unconstrained composition elaboration plus wrong
namespace qualifications; it was fixed with typed intermediate maps. All failed
sources and logs remain in dev/probe/runs. No dependency/environment/toolchain
was rebuilt or edited; no Git changes, installs or sub-agents were used.

## Artifact hashes

The full current inventory is in `SHA256SUMS`, including this handoff. A manifest
cannot include its own digest. Digests of all other created files follow below;
pre-existing TASK/environment/Imp-probe files are excluded. Historical handoffs
and checksum inventories are preserved under `dev/history/`.

<!-- ARTIFACT_DIGESTS -->

```text
f6cdb8b553555a9edf4d3002cb8ecccfd0ec75dd9dd8a65d47c9e3cae393bb84  REPORT.md
79f56c188352b22e1ad7ff757271d207882242d623e4535e1746eddd980f4d1a  build/AuditHoleFibre-001.json
8443c4074359539966560c8799d42edd43a7c282faee87c33be215065cc08539  build/AuditHoleFibre-001.log
35e136a79903e8b1f5841976abb1a344ff6c160aceb9f770519aec147bf7aee1  build/AuditHoleFibre-001.source.lean.txt
8df6a680c6354f344fcb59788b08aba225ba57a346d8ce9e5bd98afd3bf1b1f4  build/AuditHoleRayParam-001.json
1bd471cb8c7b1611f61cba6cded3014054afc96747c25df76d228b24a0d52ffc  build/AuditHoleRayParam-001.log
2e6bca01a380bde4d74df6dc41887cb0f7f92b9a1e032cef9d54da75a05c64de  build/AuditHoleRayParam-001.source.lean.txt
e695b908fa83ea7fb4aff55c8d62af8dd2dd6915241b63f98171b3c5aa9d6c25  build/HoleBodyCompact-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleBodyCompact-001.log
067b1e0160fd9bb53da402998799e743d9c37d8092672ffb5cd8f082ea5f89b0  build/HoleBodyCompact-001.source.lean.txt
2fba01ecc2034d33fc868b68f7667e084e3eb0aa35864743f4bf67e9fa063728  build/HoleBoundaryFibre-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleBoundaryFibre-001.log
3d03bb565ceea783fbc8b060bdd262b0818cb664ebb955539f669b2d15884261  build/HoleBoundaryFibre-001.source.lean.txt
aa2cc612f6996e9728a4b28238e6a41139f0e65b53078b393dab6f44786d23a9  build/HoleChartTransport-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleChartTransport-001.log
ed77afddbb4b31a66a35a32e6dfabd374958bc2d28c5e6e96b1e53b2910141a8  build/HoleChartTransport-001.source.lean.txt
e55634b0459647e7c533e1ecf01f156214607d09b8804b531a85719db2d55534  build/HoleCoreParam-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleCoreParam-001.log
2315e87ccf91a9da7313e3f61b9a83474683972a1133ca6c89b203c26b7e4540  build/HoleCoreParam-001.source.lean.txt
56dcc3b5a34cbb0e3eed8334b69ce0a1fa3078c3d64c9558085c709d3a8a24ed  build/HoleFibreFormula-001.json
196727c6da3d701b48737cbe1cd4b4a56876052bf9b7060500cc643c2c89362b  build/HoleFibreFormula-001.log
4d81f0bc888763bf55f5ac1013a63da9b292e3d5c72fb271fd585afe59ec8232  build/HoleFibreFormula-001.source.lean.txt
91340f7af63671356e344596821ac08368acd6579b30706b9884414d910c59fb  build/HoleFibreObstruction-001.json
19387f6d53165138524aca039f8b83f519d7017e613f3d391a14255288e2b156  build/HoleFibreObstruction-001.log
be679faff78b38db43c24111de480645fce057d031b5d26661ad22e5f8cb2dc5  build/HoleFibreObstruction-001.source.lean.txt
ecfcdc9766888fdb88fd2c7c0d63709f3b53b27e5f95a2a1a163ae22d4630d12  build/HoleRayParam-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleRayParam-001.log
fc75fe77cacb3c437adf40dcf922f3d7b4b015d7d05190f9d05fa2b97b63b14e  build/HoleRayParam-001.source.lean.txt
253ce9a3f7537732e3bca0ad2b0e214572d52b199666f40b1e025c5db06591ce  build/HoleRayParamPlaced-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleRayParamPlaced-001.log
520e13b4a2aa592f5f307ba4c846694742d850aeea6390cad419dcec7cc50ffc  build/HoleRayParamPlaced-001.source.lean.txt
1bd7c2e44565900b76e63f9e42fdec7da26689f3857534da8bfca8e593674c7b  build/HoleStripLocal-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleStripLocal-001.log
eb6f7f6e5bd71fec535e5c6f803262b6debb1358570707e36eb563a098c10f78  build/HoleStripLocal-001.source.lean.txt
ce414d71b1c8fdf032ffbd1119507a021aa16d8dff8fc3a79fd981af653cd30b  build/HoleTubeLift-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleTubeLift-001.log
b5ea509e87d7f38e7686e162141a6157eb10ee69627f03852ec0f9314e643171  build/HoleTubeLift-001.source.lean.txt
c5ae0af910286a36f4712eed2069741447c8d12153faff548516cc85e7b246df  build/HoleTubeStrip-001.json
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  build/HoleTubeStrip-001.log
c6cff0748df643e95e77007a85a1f22fbdc084e96b5def0a0e6cc1bc1f14a8bf  build/HoleTubeStrip-001.source.lean.txt
0790825f8c068977803b341e3b774a1f93d23f46689536c7fc4ec0105eb70ddd  dev/history/HANDOFF.md.followup0
a40e52e3eaf78791726935c8555ce490a28e4ab2f5cb289ab04ee90e77419eb8  dev/history/HANDOFF.md.followup1-M1
9b17adb1b72328e373695f29d9664d91fcb94a2145e2e1775e907c7ccefd1c0f  dev/history/REPORT.md.followup0
d31ada03647f80c64b1a2dbe0b5c6982e820cf75e4b7bb9a958da1d134664b22  dev/history/SHA256SUMS.followup0
067b1e0160fd9bb53da402998799e743d9c37d8092672ffb5cd8f082ea5f89b0  dev/probe/HoleBodyCompact.lean
bcc7799a8ccce5578f681133ce9976bd8d7bb63009a71bbb0cf9987aa51284ac  dev/probe/HoleBodyStage.lean
3d03bb565ceea783fbc8b060bdd262b0818cb664ebb955539f669b2d15884261  dev/probe/HoleBoundaryFibre.lean
ed77afddbb4b31a66a35a32e6dfabd374958bc2d28c5e6e96b1e53b2910141a8  dev/probe/HoleChartTransport.lean
2315e87ccf91a9da7313e3f61b9a83474683972a1133ca6c89b203c26b7e4540  dev/probe/HoleCoreParam.lean
4d81f0bc888763bf55f5ac1013a63da9b292e3d5c72fb271fd585afe59ec8232  dev/probe/HoleFibreFormula.lean
be679faff78b38db43c24111de480645fce057d031b5d26661ad22e5f8cb2dc5  dev/probe/HoleFibreObstruction.lean
a94001a18fd442e1482579ab235eae3826cc2f3064d71737a14e40c0657756ea  dev/probe/HoleParamImports.lean
fc75fe77cacb3c437adf40dcf922f3d7b4b015d7d05190f9d05fa2b97b63b14e  dev/probe/HoleRayParam.lean
520e13b4a2aa592f5f307ba4c846694742d850aeea6390cad419dcec7cc50ffc  dev/probe/HoleRayParamPlaced.lean
eb6f7f6e5bd71fec535e5c6f803262b6debb1358570707e36eb563a098c10f78  dev/probe/HoleStripLocal.lean
b5ea509e87d7f38e7686e162141a6157eb10ee69627f03852ec0f9314e643171  dev/probe/HoleTubeLift.lean
c6cff0748df643e95e77007a85a1f22fbdc084e96b5def0a0e6cc1bc1f14a8bf  dev/probe/HoleTubeStrip.lean
69410238e2694f9626e42751120ef994cc052eb6caf382935ff8ad92fa50bb82  dev/probe/objs/HoleBodyCompact.olean
0f005f521d2f7fa2682c95f54cfcf4e1931f96850f66a82ed86b73f649795ebe  dev/probe/objs/HoleBoundaryFibre.olean
bfc7001116ef47192b872c206f8333a7d0ea70f873361f0fd83eb9999843c36d  dev/probe/objs/HoleChartTransport.olean
139353f7cf6b22a4905a57a94c3d5f2835f298479584935e7b57ecf43c1da547  dev/probe/objs/HoleCoreParam.olean
833374b846eccbd55dfdd78373fa861f7bbcd23c74ad2c5fb4d9df8a335988ca  dev/probe/objs/HoleFibreFormula.olean
51f6e95d8e58aee9a9863625505ea94a7f291b338a111e8a1e20d1becf8e1aa5  dev/probe/objs/HoleFibreObstruction.olean
8168fcc6c865b434f4b1d6924e0850803b10e9b083841c6665565164ad684b83  dev/probe/objs/HoleRayParam.olean
af2d56a96e71af527dd1f13cff102ecd16f8443f1f690679cb69a57b0149e2e8  dev/probe/objs/HoleRayParamPlaced.olean
f17dba0a070e21c8dc6053e8a2db14ff75b641f8854583b087de1f77d4180af5  dev/probe/objs/HoleStripLocal.olean
651692b7048ab4c8ec355f2e90a25989cb3b4606fe6e960b2751ed7cf196baba  dev/probe/objs/HoleTubeLift.olean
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
033e7e7b934481647d50984936b87897d47dd309fa7e5a6ad37456c877012412  dev/refresh_inventory.py
11c65d53f90ee97afba507958a7237057a27a92cfbe3118ac1572ab1c5d08398  objects/AuditHoleFibre.olean
9d38dd623024eded982c531fdab858de24eb72cf486dd8c284eda895e0ce2bdc  objects/AuditHoleRayParam.olean
69410238e2694f9626e42751120ef994cc052eb6caf382935ff8ad92fa50bb82  objects/HoleBodyCompact.olean
0f005f521d2f7fa2682c95f54cfcf4e1931f96850f66a82ed86b73f649795ebe  objects/HoleBoundaryFibre.olean
bfc7001116ef47192b872c206f8333a7d0ea70f873361f0fd83eb9999843c36d  objects/HoleChartTransport.olean
139353f7cf6b22a4905a57a94c3d5f2835f298479584935e7b57ecf43c1da547  objects/HoleCoreParam.olean
833374b846eccbd55dfdd78373fa861f7bbcd23c74ad2c5fb4d9df8a335988ca  objects/HoleFibreFormula.olean
51f6e95d8e58aee9a9863625505ea94a7f291b338a111e8a1e20d1becf8e1aa5  objects/HoleFibreObstruction.olean
8168fcc6c865b434f4b1d6924e0850803b10e9b083841c6665565164ad684b83  objects/HoleRayParam.olean
af2d56a96e71af527dd1f13cff102ecd16f8443f1f690679cb69a57b0149e2e8  objects/HoleRayParamPlaced.olean
f17dba0a070e21c8dc6053e8a2db14ff75b641f8854583b087de1f77d4180af5  objects/HoleStripLocal.olean
651692b7048ab4c8ec355f2e90a25989cb3b4606fe6e960b2751ed7cf196baba  objects/HoleTubeLift.olean
2369f0d858c2ff1b75c6fd3d17c52fb549ba31a9cccb58e7d48576fd1e3d62f3  objects/HoleTubeStrip.olean
35e136a79903e8b1f5841976abb1a344ff6c160aceb9f770519aec147bf7aee1  source/AuditHoleFibre.lean
2e6bca01a380bde4d74df6dc41887cb0f7f92b9a1e032cef9d54da75a05c64de  source/AuditHoleRayParam.lean
067b1e0160fd9bb53da402998799e743d9c37d8092672ffb5cd8f082ea5f89b0  source/HoleBodyCompact.lean
3d03bb565ceea783fbc8b060bdd262b0818cb664ebb955539f669b2d15884261  source/HoleBoundaryFibre.lean
ed77afddbb4b31a66a35a32e6dfabd374958bc2d28c5e6e96b1e53b2910141a8  source/HoleChartTransport.lean
2315e87ccf91a9da7313e3f61b9a83474683972a1133ca6c89b203c26b7e4540  source/HoleCoreParam.lean
4d81f0bc888763bf55f5ac1013a63da9b292e3d5c72fb271fd585afe59ec8232  source/HoleFibreFormula.lean
be679faff78b38db43c24111de480645fce057d031b5d26661ad22e5f8cb2dc5  source/HoleFibreObstruction.lean
fc75fe77cacb3c437adf40dcf922f3d7b4b015d7d05190f9d05fa2b97b63b14e  source/HoleRayParam.lean
520e13b4a2aa592f5f307ba4c846694742d850aeea6390cad419dcec7cc50ffc  source/HoleRayParamPlaced.lean
eb6f7f6e5bd71fec535e5c6f803262b6debb1358570707e36eb563a098c10f78  source/HoleStripLocal.lean
b5ea509e87d7f38e7686e162141a6157eb10ee69627f03852ec0f9314e643171  source/HoleTubeLift.lean
c6cff0748df643e95e77007a85a1f22fbdc084e96b5def0a0e6cc1bc1f14a8bf  source/HoleTubeStrip.lean
```
