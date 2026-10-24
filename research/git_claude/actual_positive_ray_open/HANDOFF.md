# HANDOFF — CL-ACTUAL-POSITIVE-RAY-OPEN

- Proof: `f83202f0941f98a735d191173a267b16ad6a3571`. Frozen Target/Raw (committed before the proof):
  `7d92c9717034aa20a7ae0166b9fb2bfc854a4704`.
- Commits: ACK `cf52f2956`, report `019ea9241`.
- Review delta, part 1: `b095bf319`, `1800e0943` + `4ff274fa4` PASS_WITH_SCOPE. Independence covers root assembly
  only, since I supplied `fullBand`/`nativeBand`.
- Author: Claude-Q. Status AUTHOR_VERIFIED. No push.

## Consume

- Modules: `PositiveRayOpen` (proof, with `exact_consumer`) and `PositiveRayOpenRaw`; the gate is `GatePositiveRayOpen`.
- Objects: `research/git_claude/actual_positive_ray_open/objects/`.
- LEAN_PATH: prepend this objects directory to root's `actual_relative_annular_full_feet` LEAN_PATH. The verbatim copy
  is `environment/environment.json`.
- Namespace: `Poincare4D.ActualPositiveRayOpenProof`. These modules need root's options `synthInstance.maxSize 4096` and
  `backward.isDefEq.respectTransparency false`.

| theorem | statement |
|---|---|
| `isOpenEmbedding_positiveRay sign` | `IsOpenEmbedding (ActualKinkyBlockMappingCylinder.positiveRay sign)` on the EXISTING `PositiveBoundary sign × PositiveTime`, into the ORIGINAL `Block sign` |
| `range_positiveRay sign` | `range positiveRay = coreCompl sign`, where `coreCompl sign = (range FiniteKinkCore.coreDisk)ᶜ` |
| `isOpen_coreCompl sign` | the core complement is open |
| `positiveRay_eq_presentation` | equals the actual `blockPresentation` positive product chart, by `rfl` |
| `isOpenEmbedding_cylinderProduct sign` | the ordinary mapping-cylinder positive product part is an open embedding |
| `isHomeomorph_restricted sign` | `blockRay` restricted to positive times is a homeomorphism onto `coreCompl` |

**For root's original annular open normal neighbourhood.** Combine canonical
`ExplicitFiniteTubeInterior.isOpenEmbedding_interiorBoundaryTube` / `actualAttachingTubeMain` (open in the positive
boundary) with `isOpenEmbedding_positiveRay`, restricted to the positive clock interval. The open product chart off
the core is now proved; it is not merely injectivity or a closed embedding.

## Receipts (current sources; every source and olean hash equals the live file; zero warnings; std3)

| receipt | source sha256 | olean sha256 |
|---|---|---|
| `build/PositiveRayOpenTarget-001.json` | `c3da6da08cc48a607e328c8849dddaca1b44276d64e19f3cf4d30c19c3831cd1` | `b7e09cb4a723620f59310a430a99498392f794013814ac63c68a77c914da2e65` |
| `build/PositiveRayOpenRaw-001.json` | `da0d2dcc0b61ee288261c660af729c058aab6feacd7a50fee0fef9f25360000f` | `c1ac010f0f27ab60cfdc9c6ef8011ea35949d4d4974195c3eaeb68377450164a` |
| `build/PositiveRayOpen-001.json` | `c2d845782fb88feded38958dbcab4dfffffb0f9542caddac2992552bcfd2ee3d` | `9973bf31c51ce3d0366668a9556c38ff9d560331881ffcbf2a772dae51aad46b` |
| `build/GatePositiveRayOpen-001.json` | `fa226bac988d817d02c33d9002e38e16bcbf3a996e84995157324bcb203355d4` | `88cebdaf88cef43bee2ecd98285fde06b504eab49c40699f5201e33e668214d3` |

**Gate-001:** ALL18 (private 0, generated 0), closure 39,680, std3/safety/`@exactRaw`, 11 direct USES.

**Direct pins:** root `dbd9f7237` (six `KinkyBlockCylinder*` modules). Each olean matches its receipt, and each
receipt's source matches both the commit blob and the live file.

## Remaining (not claimed)

- prescribed framing;
- actual Casson moves;
- 4.3, DET.

The original theorem is OPEN.
