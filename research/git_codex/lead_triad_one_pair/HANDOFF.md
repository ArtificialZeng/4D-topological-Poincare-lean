# LEAD-CX-TRIAD-PAIR handoff

Status BLOCKED by a concrete corner smoothness obstruction at item 1.
Construction stopped. No process remains running for this task.
The original `poincare_4d_topological` remains INCOMPLETE.

## Deliverables and exact scope

- PLAN.md was written first. It describes the explicit standard cancelling
  2/3 pair, both attaching formulas, all spaces and cuts, and every field
  and subfield of the frozen contract.
- LocalCornerObstruction.lean proves that the local smooth corner germ
  dictated by the seam and full free-face equations cannot have an
  injective five-dimensional derivative. Probe 008 and official build 001
  pass. This is the exact kernel-checked obstruction.
- CornerModel.lean verifies the polynomial model (u,v,z) -> (u*v,u-v,z),
  its injectivity on the quadrant, and its noninjective corner derivative.
  It also derives final-boundary membership and zero upper-collar normal
  coordinate directly from the exact OneTriad full-free-face equations.
  Probe 011 and official build 001 pass.
- The conflicting field is `OneTriad.three_cells_tangent` at a 3-handle
  corner attaching inside the preceding 2-free face, together with the
  standard handle smoothness, characteristic smoothness, seam, complete
  `threeLayer.upper_eq`, and smooth final boundary/collar requirements.
  REPORT.md gives the corner in the explicit attaching formulas and the
  mathematical local-chart derivation.
- That manifold-chart derivation is a written argument. A Lean theorem
  deriving False from an arbitrary complete OneTriad record has not been
  proved. No global nonexistence theorem is claimed.
- `OnePair.triad` and `OnePair.triad_boundary` are absent. The quotient,
  smoothness, collar/transport, homology-basis and assembly construction
  modules requested in items 2 and 3 were stopped under item 1. The
  requested triad-anchor exact-type audit is consequently unavailable.
- AuditCorner passes for the delivered obstruction. It checks three exact
  local theorem types, all 23 owned declarations including private/generated
  constants, safety, absence of owned axioms, standard axioms, and the
  explicit 36,994-constant closure. Unknown constants throw before the
  visited cache. It explicitly confirms the requested triad anchors are
  absent. The audit module itself owns zero declarations.

## Official receipts

| Module | Receipt | Exit | Failed official builds |
|---|---|---|---|
| LocalCornerObstruction | build/LocalCornerObstruction-001.json | 0 | 0 |
| CornerModel | build/CornerModel-001.json | 0 | 0 |
| AuditCorner | build/AuditCorner-001.json | 0 | 0 |

All three receipts match the current source, snapshot, log, object and
prepared environment SHA-256. The 240-second / 8-GiB caps were retained.
The official audit prints ALL_OWNED_SAFE_STD3_KNOWN_CLOSURE PASS. Its closure
axioms are exactly propext, Classical.choice and Quot.sound.

## Probe counters and archived diagnosis

| Module | Failed probes | Runs and current status |
|---|---|---|
| Imp | 0 | 001 exit 0, lead's prepared import evidence |
| CornerApi | 1 | 002 exit 1, exploratory unknown API names |
| LocalCornerObstruction | 4 | 003-006 exit 1, 007-008 exit 0 |
| CornerModel | 1 | 009 exit 1, 010-011 exit 0 |
| AuditCorner | 0 | 012 exit 0 |

LocalCornerObstruction's failed probes concerned derivative-chain point
normalization, real-module elaboration, and a redundant simplifier goal.
These were resolved in the current source. CornerModel's failed probe
concerned differentiability of vector notation, Fin.cases reduction and
squared algebraic identities. These were resolved in the current source.
No watchdog kill or strike threshold occurred. No proof failure is being
used as mathematical evidence for the defect.

## Frozen dependency provenance and boundaries

The target SHA-256 is
`e25817ffb0f7a35e430a1464265488115e0b48ec4447e015e59172b76ea1c249`,
matching TARGET_FREEZE.sha256. The original R3 target, Instances and
InstanceOnePair source/snapshot/object hashes match their original official
exit-0 receipts. Those dependencies were read-only and were not rebuilt.

No environment edit, Git operation, installation, network, sub-agent or
outside-scope write was performed. Existing WIP and reference sources were
preserved.

## File fingerprints

The following SHA-256 inventory includes every regular scope file except
this handoff and FILES.sha256. It also includes the pre-existing prepared
environment/import evidence. This handoff's digest is recorded in
FILES.sha256, which covers every scope file except itself.

- `PLAN.md` — `53a8d5e2d0d18533390f95cc6b2f06573e5b778343ade61f477f2bb814289c3a`
- `REPORT.md` — `2778a7c2508e578f9f8c09f4b6c1fcea37fe319b1419a4c63e869ae63faddb48`
- `build/AuditCorner-001.json` — `d66e544c39bebce8dd59704bda8788d6db760e217939376c1ce8b8c8b5f7283e`
- `build/AuditCorner-001.log` — `330c16b3c17a512ac9d50da58881cfb9d3d9f561d2a05d7fabb8f9644f405925`
- `build/AuditCorner-001.source.lean.txt` — `311cd5d86fe22cf75d559201c4f2dcc412b57508213a7c80fdf22a791c55c8d4`
- `build/CornerModel-001.json` — `d250f8cdf833fdc9164c11c73c842a89e6dde541a118bc9ea92c35be342a103a`
- `build/CornerModel-001.log` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `build/CornerModel-001.source.lean.txt` — `82568fca3a4b326ce494ef1ccd3347c9451fb6e705a13a4eef034e265ce33e0e`
- `build/LocalCornerObstruction-001.json` — `1870493b72a56e738a038f80788ffbc7d9884b37e11ee4f22316b9bd58dec883`
- `build/LocalCornerObstruction-001.log` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `build/LocalCornerObstruction-001.source.lean.txt` — `a7d6f13a02554d5f925b1d17b28efcfe059eb04371c6552114d84d39292568a7`
- `dev/probe/AuditCorner.lean` — `311cd5d86fe22cf75d559201c4f2dcc412b57508213a7c80fdf22a791c55c8d4`
- `dev/probe/CornerApi.lean` — `15aadb62814410d308dfbd990a8eb27bfb2ccba41681946a8749cf4d66bd233a`
- `dev/probe/CornerModel.lean` — `82568fca3a4b326ce494ef1ccd3347c9451fb6e705a13a4eef034e265ce33e0e`
- `dev/probe/Imp.lean` — `839dfa2c48839ca51e98d7c7c7797cb7387e134b777d211f56652f63e457b4f0`
- `dev/probe/LocalCornerObstruction.lean` — `a7d6f13a02554d5f925b1d17b28efcfe059eb04371c6552114d84d39292568a7`
- `dev/probe/run.py` — `2fdf4e6e9dfb2c70b53b3617fc23a5fff80ab1acaaeb85ef308786d706a488c5`
- `dev/probe/runs/001-Imp/Imp.lean.txt` — `839dfa2c48839ca51e98d7c7c7797cb7387e134b777d211f56652f63e457b4f0`
- `dev/probe/runs/001-Imp/log.txt` — `d6eac7e5c86b498b1ac713f1d29244d5acc63bd16ebe1b53f78b2836bb1a929a`
- `dev/probe/runs/002-CornerApi/CornerApi.lean.txt` — `15aadb62814410d308dfbd990a8eb27bfb2ccba41681946a8749cf4d66bd233a`
- `dev/probe/runs/002-CornerApi/log.txt` — `3d0fd83037e996b59f79a760f5c1fcbb75b200cd0f2317b8f94eba222bda0d8d`
- `dev/probe/runs/003-LocalCornerObstruction/LocalCornerObstruction.lean.txt` — `30b6b850e5b787dcda80c4b85346c12a93b607f883c559d6a114b4ae317fb988`
- `dev/probe/runs/003-LocalCornerObstruction/log.txt` — `85485b864f4fc3bbc1c7ee4dc605da587526e2e4f1f61ac189d744b2889a1264`
- `dev/probe/runs/004-LocalCornerObstruction/LocalCornerObstruction.lean.txt` — `85b825b84138ec1626c6a06548cfeece2efb5d9de691bb0bf3a1d7ec15f21bc8`
- `dev/probe/runs/004-LocalCornerObstruction/log.txt` — `f88e5fbf45a374c7885e913cc0e90dbcea4db139531c28e3d38ee4fff62c10be`
- `dev/probe/runs/005-LocalCornerObstruction/LocalCornerObstruction.lean.txt` — `b772d562cf46335904f88a9e3e23cb2c0e894369551a6d99d1e0243893919c3c`
- `dev/probe/runs/005-LocalCornerObstruction/log.txt` — `da0265142ffaa31f947ab4110e633b4d5df6832231f0e300a1cc65b54e0e714f`
- `dev/probe/runs/006-LocalCornerObstruction/LocalCornerObstruction.lean.txt` — `4ba530577a907a916ad7fccea95775781debdb77a3e4f2f930056a529893d7b2`
- `dev/probe/runs/006-LocalCornerObstruction/log.txt` — `03d05aceaa25a7fb5c36dd65eebd4cc6e9e63acb3d4ccc16aed35c49d9efc29b`
- `dev/probe/runs/007-LocalCornerObstruction/LocalCornerObstruction.lean.txt` — `ef03f0dc8b3eb9f6a87105d80c39f7ced86efd2b44133c144bf37d9d13aa3316`
- `dev/probe/runs/007-LocalCornerObstruction/log.txt` — `1e70cb6576b8ed751dde88aae39d8e87d57aa9f7a5b10aae3fd9f1fea6cecf27`
- `dev/probe/runs/008-LocalCornerObstruction/LocalCornerObstruction.lean.txt` — `a7d6f13a02554d5f925b1d17b28efcfe059eb04371c6552114d84d39292568a7`
- `dev/probe/runs/008-LocalCornerObstruction/log.txt` — `c8798bdf6e2c118b9eedffa5cc971f920e0ecbb37836a0da442562c0610bbb93`
- `dev/probe/runs/009-CornerModel/CornerModel.lean.txt` — `661bafe9e78225a98c5038605c3f217e6b725973cda7d54ba9f36d8313f3b856`
- `dev/probe/runs/009-CornerModel/log.txt` — `35c264583b25127881a2ba4c4b171a3ed677617d595b628daef3fc527e0676c0`
- `dev/probe/runs/010-CornerModel/CornerModel.lean.txt` — `e4c0b0495c4390c58349e7b6328fcaf75ca1ee7c68b3315e687d5ec510a9eeb4`
- `dev/probe/runs/010-CornerModel/log.txt` — `beafa486da32b10420d74a11f22c713f8ed80933fc5eb4c183a00fda7b9e2084`
- `dev/probe/runs/011-CornerModel/CornerModel.lean.txt` — `82568fca3a4b326ce494ef1ccd3347c9451fb6e705a13a4eef034e265ce33e0e`
- `dev/probe/runs/011-CornerModel/log.txt` — `5ee08a7c858c575ca68b0e41f02e4f7443ea31d473daca926a889f8c8a1b1151`
- `dev/probe/runs/012-AuditCorner/AuditCorner.lean.txt` — `311cd5d86fe22cf75d559201c4f2dcc412b57508213a7c80fdf22a791c55c8d4`
- `dev/probe/runs/012-AuditCorner/log.txt` — `0dbe760223c444534b47b66e554606c0c8ebe727c2d28f6a37e8791ddeb107e6`
- `environment/build.py` — `d25f426c1ccf9d753dc6f85853c8d5799f6420fa1d315e8a789b9f7c3f826434`
- `environment/environment.json` — `1090111409c90c2b4e0640c2aea93b51b294fe971c5cbf08282d374b917a3dc8`
- `objects/AuditCorner.olean` — `c95f8c72b98e856f59dcabf11d428bcac27bb6a16fc76ea2e0c95ae0a8def1f0`
- `objects/CornerModel.olean` — `9ec1c43c1d1d37a9ec467ad5373a29b542051eb9332ef911a9cf7ecfe171ea7b`
- `objects/LocalCornerObstruction.olean` — `a00015d458b080c119d2138722aa03fd559e22b2ccb6aeba876c7f8d44aea27f`
- `source/AuditCorner.lean` — `311cd5d86fe22cf75d559201c4f2dcc412b57508213a7c80fdf22a791c55c8d4`
- `source/CornerModel.lean` — `82568fca3a4b326ce494ef1ccd3347c9451fb6e705a13a4eef034e265ce33e0e`
- `source/LocalCornerObstruction.lean` — `a7d6f13a02554d5f925b1d17b28efcfe059eb04371c6552114d84d39292568a7`
