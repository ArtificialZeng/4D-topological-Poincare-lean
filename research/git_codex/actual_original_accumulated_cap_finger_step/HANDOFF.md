# LEAD-CX-Q2 phase 2 final handoff

Status: DONE — AUTHOR COMPILED / SOURCE BOUND / THROWING AUDITS PASS.

The frozen raw step supplier, literal consumer and frozen iteration supplier are proved. Initial state remains assumed; no unconditional original application. The decreasing set is the remaining interior lens–cap mixed pairs; each finger ADDS two physical cap double images and four ordered self-pairs. No simultaneous final signed-chart ledger or original Poincaré completion is claimed. Independent implementation review and lead commit/integration remain pending. No next packet was started.

Entry points:

- `source/CapFingerCore.lean`: `originalAccumulatedCapFingerStepTarget_holds`.
- `source/CapFingerMain.lean`: `exact_raw_original_accumulated_cap_finger_step`.
- `source/CapFingerIteration.lean`: `originalAccumulatedCapFingerIterationTarget_holds`.
- `source/CapFingerAudit.lean`: final aggregate (with Owned/Contracts/Consumption gates).
- `INITIAL_STATE.md`: per-field supplier / NO SUPPLIER accounting and next packet boundary.
- `REPORT.md`, `PHASE2_VERIFICATION.json`, `verification_binder.py`: proof scope, all failures and reproducible source binding.

All three frozen sources and phase-1 evidence are preserved; the phase-1 handoff/checksum and every incremental phase-2 handoff are archived under dev/probe/phase2/. No Git state or other scope changed.

## Official receipts

| Receipt | Exit | Peak GiB |
|---|---:|---:|
| `CapFingerAudit-001.json` | 0 | 4.567 |
| `CapFingerAuditConsumption-001.json` | 0 | 4.646 |
| `CapFingerAuditContracts-001.json` | 0 | 4.598 |
| `CapFingerAuditOwned-001.json` | 0 | 5.177 |
| `CapFingerCore-001.json` | 0 | 4.598 |
| `CapFingerFinish-001.json` | 0 | 4.695 |
| `CapFingerFiniteWalk-001.json` | 0 | 1.479 |
| `CapFingerIteration-001.json` | 0 | 4.605 |
| `CapFingerMain-001.json` | 0 | 4.585 |
| `CapFingerTypes-001.json` | 0 | 2.486 |
| `CapFingerUpdate-001.json` | 0 | 4.613 |
| `CapFingerWindow-001.json` | 0 | 4.864 |
| `OriginalAccumulatedCapFingerIterationTarget-001.json` | 0 | 4.596 |
| `OriginalAccumulatedCapFingerStepLiteral-001.json` | 0 | 4.619 |
| `OriginalAccumulatedCapFingerStepTarget-001.json` | 0 | 4.62 |

Official failure counts: `{"OriginalAccumulatedCapFingerStepTarget": 0, "OriginalAccumulatedCapFingerStepLiteral": 0, "OriginalAccumulatedCapFingerIterationTarget": 0, "CapFingerTypes": 0, "CapFingerWindow": 0, "CapFingerUpdate": 0, "CapFingerFinish": 0, "CapFingerCore": 0, "CapFingerMain": 0, "CapFingerFiniteWalk": 0, "CapFingerIteration": 0, "CapFingerAuditOwned": 0, "CapFingerAuditContracts": 0, "CapFingerAuditConsumption": 0, "CapFingerAudit": 0}`.
Probe failure counts: `{"CapFingerFinish": 1, "CapFingerTypes": 4, "CapFingerWindow": 5}`. Every failure/diagnosis is recorded in REPORT.md; all evidence is retained. No three-strikes threshold was reached.

Audit: {"owned": 105, "private": 0, "generated": 46, "closure": 94689, "suppliers": 13, "exact_targets": 3, "literals": 1}. Standard axioms only; safe owned declarations and actual closure. Exact frozen step/literal/iteration types, thirteen origin-checked single consuming edges through generated auxiliaries, and bound-step-only induction checked. Binding file SHA-256: `7621597908ae0675009350cb052213ff806ee87030e9911f0c9a24d2bf550d75`.

Open lead review points: mathematical same-window/state update semantics; jointly bound initialization and fixed exit (still external, see INITIAL_STATE.md); implementation peer review and commit. The conditional implementation has no reported mathematical obstruction.

## Delivery file hashes

All scope files except the updated handoff/checksum are listed below, including immutable phase-1 evidence and preserved WIP. The handoff itself is hashed in HANDOFF.sha256; neither can include its own checksum without circularity.

- `DEPENDENCIES.json` — `df1f70a0e4fe7bb0075c26b8c49ddbc8f83ef8932b79ca687e5708e71e773c60`
- `INITIAL_STATE.md` — `73614ec051bb6f42380674b8b961981df64edfdac36c836e1189f2846f57e133`
- `PHASE2_VERIFICATION.json` — `7621597908ae0675009350cb052213ff806ee87030e9911f0c9a24d2bf550d75`
- `REPORT.md` — `e5d22c7e7fffb18d1303957d8537df9f9383c35fda38e8f445186150ce85d1f3`
- `TARGET_FREEZE.sha256` — `eeb2ea3b578729ec1900223b37268aa49de1a42944cef45e931e74fbd94a16d9`
- `TASK.md` — `82d6daf145b115a8fc350a5ef682fb1c331e9f03eaf94a9d7e31e052ed11e2ab`
- `VERIFICATION.json` — `f2102641bd8026ce8692285233fbc503b861d2cfe3a505a1cf83c3d4d531783e`
- `build/CapFingerAudit-001.json` — `9d80c8c39c02debdefa3a5a327da2415b2f717efce587a3d85d691a853a4f38f`
- `build/CapFingerAudit-001.log` — `169520a8482aa5c042e4e128eff8dbc393bc346b326afebccd27e19c724d9e50`
- `build/CapFingerAudit-001.source.lean.txt` — `4c33aff9239e36bfcc142d34519704e642a142db5787c136ad99cd6362ec7405`
- `build/CapFingerAuditConsumption-001.json` — `ccfac786f164fa4c031a4582d1ac3e16cded18bd8cc758769faab96123be4383`
- `build/CapFingerAuditConsumption-001.log` — `d45f72b07c84c65516fcb90345ede3069076c2a4f8134be0f131cafd379db206`
- `build/CapFingerAuditConsumption-001.source.lean.txt` — `52f9a3b99b9848873266b5d0ba7b6c19a8d89cb558eeb8408b4735cbb98c8a79`
- `build/CapFingerAuditContracts-001.json` — `bcdeaa543c53ebdb3eedaf0776f29f9b383d835ac9f318ddc0e5edc4ac4227ee`
- `build/CapFingerAuditContracts-001.log` — `541bca5d4b02d2f1d10fbd1305ffd86eae6bdc5e0f82903995285239f8035224`
- `build/CapFingerAuditContracts-001.source.lean.txt` — `9af104d889b7d3773c809e92b93f78f9de407d0456a519225dbaaa9e65e72319`
- `build/CapFingerAuditOwned-001.json` — `d27d9a5ae50683cb5a6c9c7c9abd9b7e33bc2a52a9a50fe007204d2b3fe856e0`
- `build/CapFingerAuditOwned-001.log` — `8140200607425dd9a778bf208481fa5a2cf3f30f0cfd89b89a50d905e91c0aa1`
- `build/CapFingerAuditOwned-001.source.lean.txt` — `a392365c563d6d852e2e741da2d80082cff73cdd9fc65b8a24c85b689bd9d85d`
- `build/CapFingerCore-001.json` — `7b0b92cc266366f49d0a635ac55ea277346278da47f81ccec47d85cb873fa3be`
- `build/CapFingerCore-001.log` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `build/CapFingerCore-001.source.lean.txt` — `4d219a133e47e64f2fefd23ca6716f5d412f21a32b5b1ee01f42d57918ead345`
- `build/CapFingerFinish-001.json` — `21d26b6877cf271e8e259724f3bac797d616fe67f0f4d7dd62ae009736d901c3`
- `build/CapFingerFinish-001.log` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `build/CapFingerFinish-001.source.lean.txt` — `83b066ea9118f7d754d075b1b77ee9509d8208bdd30299a6d0bef1209e94128e`
- `build/CapFingerFiniteWalk-001.json` — `5e14226714d83403ae62ac5bb70d04d469c395a94654b3544026d3e48f670741`
- `build/CapFingerFiniteWalk-001.log` — `0daec12b865b988d30e585aa64f370ad1850d0991b2e1f11b38e4a6db415ef34`
- `build/CapFingerFiniteWalk-001.source.lean.txt` — `dacbacd8ab0da6e380fc684a4b4a7f900c4a642911c43e64a75571f95c334904`
- `build/CapFingerIteration-001.json` — `c28105d2bbfbe42457dea5c19c4e395af6eb03c1d76aada2c0d7ba74635a4699`
- `build/CapFingerIteration-001.log` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `build/CapFingerIteration-001.source.lean.txt` — `fef2f59ad7a27f902ce37a45b785d5c5e233d24c31efa0b2fb5f7bfc3ce936b9`
- `build/CapFingerMain-001.json` — `d5463721cdab6befa9b759cc7dca80ebf663c755127c0eb7729230d054e19edd`
- `build/CapFingerMain-001.log` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `build/CapFingerMain-001.source.lean.txt` — `eb061773318235601fe2f003c20c7fb6354301e9f17ff0cea2b5e708e4a6da9c`
- `build/CapFingerTypes-001.json` — `8230bec705e24c95491e83ad1b431bbbcbaaf2ff679590b5b8c9526fb2fa61a4`
- `build/CapFingerTypes-001.log` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `build/CapFingerTypes-001.source.lean.txt` — `c1c96ba98f7c22ad10ce215f768c2cc561e3b004de12647fb97ea4930053c194`
- `build/CapFingerUpdate-001.json` — `bed62b8777598a2f74c0943cbb1c35ae8c3a8a1511c39f8a47514fc50c435939`
- `build/CapFingerUpdate-001.log` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `build/CapFingerUpdate-001.source.lean.txt` — `518d972cee1e188e69095f0651faf1b9555c9cbbfc3ca2a12d020798c834d7d6`
- `build/CapFingerWindow-001.json` — `e647f1f9e9c5b67ba300f8706c151527cc4f4c9dd7e5d40859fb7cd7334c1462`
- `build/CapFingerWindow-001.log` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `build/CapFingerWindow-001.source.lean.txt` — `a5f208744748d725b8011f3c675cf4a42c6e79413978a5ce4c9c81fa94f24665`
- `build/OriginalAccumulatedCapFingerIterationTarget-001.json` — `c0aecb23b7ce44f6bc3176fa523045ff76b5cf121caf6e2a11190d09a0d23ca0`
- `build/OriginalAccumulatedCapFingerIterationTarget-001.log` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `build/OriginalAccumulatedCapFingerIterationTarget-001.source.lean.txt` — `e0e6489afccd1d1f72767b0b071663589bfceaffcf66ad0b800ff1ec16c145df`
- `build/OriginalAccumulatedCapFingerStepLiteral-001.json` — `a25fa8cda638e9aacbd9afbe7c54c55160c48ac0d34c1b7b7af83827b65c556d`
- `build/OriginalAccumulatedCapFingerStepLiteral-001.log` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `build/OriginalAccumulatedCapFingerStepLiteral-001.source.lean.txt` — `fa5aa55437155dd22ee055032b4ba19a363fc6c8f8cbb39deb4bd39b7a893b4d`
- `build/OriginalAccumulatedCapFingerStepTarget-001.json` — `d33be87fbeafc1911e339c613e2a1145c72e8971dc69e3d953248a11e2cfd669`
- `build/OriginalAccumulatedCapFingerStepTarget-001.log` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `build/OriginalAccumulatedCapFingerStepTarget-001.source.lean.txt` — `56d4d6db801dce94fb67c2224a705681e0b17069d2c197260abd05232a65b0fb`
- `dev/probe/CapFingerAudit-001.json` — `46032d099726c565785d1bc15430132d712983886cc3bc7c86c6659c92441ab3`
- `dev/probe/CapFingerAudit-001.log` — `169520a8482aa5c042e4e128eff8dbc393bc346b326afebccd27e19c724d9e50`
- `dev/probe/CapFingerAudit-001.olean` — `c4de00a091c7d9453c07c538e8a181e8d6456c532254abf7b0b7ed8aa49dc867`
- `dev/probe/CapFingerAudit-001.source.lean.txt` — `4c33aff9239e36bfcc142d34519704e642a142db5787c136ad99cd6362ec7405`
- `dev/probe/CapFingerAudit.lean` — `4c33aff9239e36bfcc142d34519704e642a142db5787c136ad99cd6362ec7405`
- `dev/probe/CapFingerAuditConsumption-001.json` — `aea44d67ddba8d7622a118620c1fea79c25a4cbbaa333f706ae5382748797071`
- `dev/probe/CapFingerAuditConsumption-001.log` — `d45f72b07c84c65516fcb90345ede3069076c2a4f8134be0f131cafd379db206`
- `dev/probe/CapFingerAuditConsumption-001.olean` — `a2a15e2c7a026fc2409c55b46b62eca562679ab8994b789b37fb6bcb40f66ce6`
- `dev/probe/CapFingerAuditConsumption-001.source.lean.txt` — `52f9a3b99b9848873266b5d0ba7b6c19a8d89cb558eeb8408b4735cbb98c8a79`
- `dev/probe/CapFingerAuditConsumption.lean` — `52f9a3b99b9848873266b5d0ba7b6c19a8d89cb558eeb8408b4735cbb98c8a79`
- `dev/probe/CapFingerAuditContracts-001.json` — `f7ff4d57b07f819d90a4ab8229b554c60dbfceaaf002659e500b564f05309d4d`
- `dev/probe/CapFingerAuditContracts-001.log` — `541bca5d4b02d2f1d10fbd1305ffd86eae6bdc5e0f82903995285239f8035224`
- `dev/probe/CapFingerAuditContracts-001.olean` — `b23c1f1134194ea1bc98c72f7ea3db86661070df630d8010544c6449ca6e7286`
- `dev/probe/CapFingerAuditContracts-001.source.lean.txt` — `9af104d889b7d3773c809e92b93f78f9de407d0456a519225dbaaa9e65e72319`
- `dev/probe/CapFingerAuditContracts.lean` — `9af104d889b7d3773c809e92b93f78f9de407d0456a519225dbaaa9e65e72319`
- `dev/probe/CapFingerAuditOwned-001.json` — `c4cdaf95fdf8bf69116a6ff372d9fd702d74d0586674f549b65147b57706938f`
- `dev/probe/CapFingerAuditOwned-001.log` — `8140200607425dd9a778bf208481fa5a2cf3f30f0cfd89b89a50d905e91c0aa1`
- `dev/probe/CapFingerAuditOwned-001.olean` — `57cef29bcac1c7e94576cec0c75208ead3c26f2f1c211815c54434c0d781a99b`
- `dev/probe/CapFingerAuditOwned-001.source.lean.txt` — `a392365c563d6d852e2e741da2d80082cff73cdd9fc65b8a24c85b689bd9d85d`
- `dev/probe/CapFingerAuditOwned.lean` — `a392365c563d6d852e2e741da2d80082cff73cdd9fc65b8a24c85b689bd9d85d`
- `dev/probe/CapFingerCore-001.json` — `e842ea70e4e1dab55dee85f14319528ac5eb4572cb0f67a8f52ab838746a379b`
- `dev/probe/CapFingerCore-001.log` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `dev/probe/CapFingerCore-001.olean` — `afb4d60df177aa4a1a6a07b90f8b33364d2e27b01d8223226a9a6d5e81fc9c4e`
- `dev/probe/CapFingerCore-001.source.lean.txt` — `4d219a133e47e64f2fefd23ca6716f5d412f21a32b5b1ee01f42d57918ead345`
- `dev/probe/CapFingerCore.lean` — `4d219a133e47e64f2fefd23ca6716f5d412f21a32b5b1ee01f42d57918ead345`
- `dev/probe/CapFingerFinish-001.json` — `01ea6fc802d61c159a087aed1c5e94d85d26581756b723a5f5ddb45e993d2e1a`
- `dev/probe/CapFingerFinish-001.log` — `ee582e4d8675af4a26f4950afa0470bbbb4f714580b7214b3b5607dc6d638116`
- `dev/probe/CapFingerFinish-001.source.lean.txt` — `666bf6f80562a5dbc7c44f13342cdf940065072354f38f611a7ff7e22a45e0fd`
- `dev/probe/CapFingerFinish-002.json` — `b9c9d8c57428dc2f613016ef5571d311bfa31799532342f9186b29e5461f2e05`
- `dev/probe/CapFingerFinish-002.log` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `dev/probe/CapFingerFinish-002.olean` — `9ecdd1f352b4eeb52a414f7a0217f9e0e6d5057785073e28104bec4dda1e6c75`
- `dev/probe/CapFingerFinish-002.source.lean.txt` — `83b066ea9118f7d754d075b1b77ee9509d8208bdd30299a6d0bef1209e94128e`
- `dev/probe/CapFingerFinish.lean` — `83b066ea9118f7d754d075b1b77ee9509d8208bdd30299a6d0bef1209e94128e`
- `dev/probe/CapFingerFiniteWalk-001.json` — `76590b8cbdda9240c50bafddeb5db6a23b793ed62dcecfa23865c30d70ffd9d7`
- `dev/probe/CapFingerFiniteWalk-001.log` — `0daec12b865b988d30e585aa64f370ad1850d0991b2e1f11b38e4a6db415ef34`
- `dev/probe/CapFingerFiniteWalk-001.olean` — `9bbfe313e08c346a1e9992dfc5a5dce60bef0957ea166c0c0aef70164730a142`
- `dev/probe/CapFingerFiniteWalk-001.source.lean.txt` — `dacbacd8ab0da6e380fc684a4b4a7f900c4a642911c43e64a75571f95c334904`
- `dev/probe/CapFingerFiniteWalk.lean` — `dacbacd8ab0da6e380fc684a4b4a7f900c4a642911c43e64a75571f95c334904`
- `dev/probe/CapFingerIteration-001.json` — `de1f406bad2b90512aa082639075b14f8b748841c86df1d1e5bc2f9615ec3119`
- `dev/probe/CapFingerIteration-001.log` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `dev/probe/CapFingerIteration-001.olean` — `c00121d65a25e4903b7beea2e455d5c13ff663f2bc7d3f1be1958406f5054505`
- `dev/probe/CapFingerIteration-001.source.lean.txt` — `fef2f59ad7a27f902ce37a45b785d5c5e233d24c31efa0b2fb5f7bfc3ce936b9`
- `dev/probe/CapFingerIteration.lean` — `fef2f59ad7a27f902ce37a45b785d5c5e233d24c31efa0b2fb5f7bfc3ce936b9`
- `dev/probe/CapFingerMain-001.json` — `51175827361237f49c6709ee3d923253bcfd3bc54c185f3774532313c8529653`
- `dev/probe/CapFingerMain-001.log` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `dev/probe/CapFingerMain-001.olean` — `a9a254fa64f6282aa7de6daafc8eb4c896e79d28e8cafa797547f4c8189dee19`
- `dev/probe/CapFingerMain-001.source.lean.txt` — `eb061773318235601fe2f003c20c7fb6354301e9f17ff0cea2b5e708e4a6da9c`
- `dev/probe/CapFingerMain.lean` — `eb061773318235601fe2f003c20c7fb6354301e9f17ff0cea2b5e708e4a6da9c`
- `dev/probe/CapFingerTypes-001.json` — `a4e16c3ef8768c3bdbc59c0258bb1edfc9e8bf0dfbe9d11cc0317844412052a5`
- `dev/probe/CapFingerTypes-001.log` — `cca749bfd767bd7a83744ceecdd56d5394388b574918564f4bf0692a3038e3b9`
- `dev/probe/CapFingerTypes-001.source.lean.txt` — `cce3794173aa23f0db525c134ae8db5cfb44a3eadc46fa4c3e41b54bb141b2fa`
- `dev/probe/CapFingerTypes-002.json` — `89bf24ada34c3bd9863ef73f0c253dcdf882eb2794c63050fed0ac5dc4aecf34`
- `dev/probe/CapFingerTypes-002.log` — `cca749bfd767bd7a83744ceecdd56d5394388b574918564f4bf0692a3038e3b9`
- `dev/probe/CapFingerTypes-002.source.lean.txt` — `09afefad69f9f79e6a453db43ee5cec45a5798f2a562b9cdb85c53c95fe72acd`
- `dev/probe/CapFingerTypes-003.json` — `ff2df2ffabd8124c3cd33ae1664e944eb14fbb7e647caa383d419b744d868347`
- `dev/probe/CapFingerTypes-003.log` — `cca749bfd767bd7a83744ceecdd56d5394388b574918564f4bf0692a3038e3b9`
- `dev/probe/CapFingerTypes-003.source.lean.txt` — `9acc56f25884de25f3214ae38c2c0cb1eef7e052cd2575e3621b75e78264edd7`
- `dev/probe/CapFingerTypes-004.json` — `3cf8c70b23d0eb9287cb4e4236cc51f78bf7be293310254b4ccd4aee60a50930`
- `dev/probe/CapFingerTypes-004.log` — `169c815ca904874cb2268d6ebf0460c7e3094d6cafb47bfd9c2f6a537d22e39c`
- `dev/probe/CapFingerTypes-004.source.lean.txt` — `ea978d9c600484357d1fa08eec72fcbe6b6215e28172bef7848fac53780fa8e7`
- `dev/probe/CapFingerTypes-005.json` — `7da58ad7413edef72f29006506e1ac65c0d9265452b51b2a6d658d8145b64c3d`
- `dev/probe/CapFingerTypes-005.log` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `dev/probe/CapFingerTypes-005.olean` — `0b801c0884a390a39e75508326d5471048beb77a932052240ce00df31076c168`
- `dev/probe/CapFingerTypes-005.source.lean.txt` — `c1c96ba98f7c22ad10ce215f768c2cc561e3b004de12647fb97ea4930053c194`
- `dev/probe/CapFingerTypes.lean` — `c1c96ba98f7c22ad10ce215f768c2cc561e3b004de12647fb97ea4930053c194`
- `dev/probe/CapFingerUpdate-001.json` — `eceab4983be43311a96384a3be83a68876774c28ad55ce1d8cb2500784b9556c`
- `dev/probe/CapFingerUpdate-001.log` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `dev/probe/CapFingerUpdate-001.olean` — `eb648f70c166ef309339178cb6ceecf5c998a6cd73edef597cf210862c97b583`
- `dev/probe/CapFingerUpdate-001.source.lean.txt` — `518d972cee1e188e69095f0651faf1b9555c9cbbfc3ca2a12d020798c834d7d6`
- `dev/probe/CapFingerUpdate.lean` — `518d972cee1e188e69095f0651faf1b9555c9cbbfc3ca2a12d020798c834d7d6`
- `dev/probe/CapFingerWindow-001.json` — `40160b5cf81a16e78f494ed8fc428d2d7421fbeff06fca17016745003ecb934e`
- `dev/probe/CapFingerWindow-001.log` — `8ddec9590db4860fe383bf993e52f34c71054f6a7fb688ac84628ffddb4139ad`
- `dev/probe/CapFingerWindow-001.source.lean.txt` — `bea7f617d5402111290ec730348471fcd02707fc151076a0bbda8ce98ff6ae0a`
- `dev/probe/CapFingerWindow-002.json` — `52f3423719ad0f13f7a879a10e896c35e1db0171bbdc818a46013b6d72590b35`
- `dev/probe/CapFingerWindow-002.log` — `cca749bfd767bd7a83744ceecdd56d5394388b574918564f4bf0692a3038e3b9`
- `dev/probe/CapFingerWindow-002.source.lean.txt` — `b7223cbfe586eb9441d977be7c81266a2af307c19bb613940fa56c3a51ba14f5`
- `dev/probe/CapFingerWindow-003.json` — `90d17505ccea604200e059d6844c390c6d2a158e8c45b049968b779260dd7cc6`
- `dev/probe/CapFingerWindow-003.log` — `cca749bfd767bd7a83744ceecdd56d5394388b574918564f4bf0692a3038e3b9`
- `dev/probe/CapFingerWindow-003.source.lean.txt` — `f6b4588b56d72784c56bd769e74dddabe33c0d577cd52f03a3a2b53258cc023c`
- `dev/probe/CapFingerWindow-004.json` — `fa75548262e2951baae0c6341ed3d525a5065d70070c544461b47ed2330a2b08`
- `dev/probe/CapFingerWindow-004.log` — `82462cf88c317e2df312a1d445d77ee423b8b497fb09b7bc2c3ad6d6a643ad77`
- `dev/probe/CapFingerWindow-004.source.lean.txt` — `187407b2ce36adc886ff79060bb9d43f7963ae19578b6154626f2e56c421050c`
- `dev/probe/CapFingerWindow-005.json` — `67a1ca679bcad847093e787bdb5facebe182d60bc4e6282b6c9ef77b8aae1385`
- `dev/probe/CapFingerWindow-005.log` — `98133ecafcd250e1d8e8a78b04df0ea17f48da33fd199c93db380baa8b5a9527`
- `dev/probe/CapFingerWindow-005.source.lean.txt` — `9d9caccc2fc86cd29d76998450bc35d77adc15084f5e67963d1da74d2285ccff`
- `dev/probe/CapFingerWindow-006.json` — `85106a708d168131b8e64cefa6a77da54e6f57eb720169bd2424269fa657c470`
- `dev/probe/CapFingerWindow-006.log` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `dev/probe/CapFingerWindow-006.olean` — `a2526e023cdda120fc6f7dd62c67e20d75b8d73ec2e61a1402aaffe7895e93a1`
- `dev/probe/CapFingerWindow-006.source.lean.txt` — `a5f208744748d725b8011f3c675cf4a42c6e79413978a5ce4c9c81fa94f24665`
- `dev/probe/CapFingerWindow.lean` — `a5f208744748d725b8011f3c675cf4a42c6e79413978a5ce4c9c81fa94f24665`
- `dev/probe/ENVIRONMENT_COPY.json` — `ceacc82e2450b9cab721ae9ccb21c6697a3b852de904e41f154c8a52de197117`
- `dev/probe/ImportProbe-001.json` — `a19ee0fe40edbddbd9fef7730fc852c614bddfea9354b7782037867ea7b225b8`
- `dev/probe/ImportProbe-001.log` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `dev/probe/ImportProbe-001.olean` — `ad8f1b5221f8ae0be2563108a784162d733777b320a874c79e5b0900f5ff21fc`
- `dev/probe/ImportProbe-001.source.lean.txt` — `1b0ad7933956290705eea38fd5b85c11fcd7c09464ce72d687ee420d27fdeee0`
- `dev/probe/ImportProbe.lean` — `1b0ad7933956290705eea38fd5b85c11fcd7c09464ce72d687ee420d27fdeee0`
- `dev/probe/OriginalAccumulatedCapFingerIterationTarget-001.json` — `b3fa8b88f76d1abfdc1d99d04d1e6bfa6c831b5ec1e31f6fd7841a8480c17d42`
- `dev/probe/OriginalAccumulatedCapFingerIterationTarget-001.log` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `dev/probe/OriginalAccumulatedCapFingerIterationTarget-001.olean` — `cf190c4e2eaae4dc475e4dae07d716342f7548b97ef6dcc1237bbd111ead0b8c`
- `dev/probe/OriginalAccumulatedCapFingerIterationTarget-001.source.lean.txt` — `e0e6489afccd1d1f72767b0b071663589bfceaffcf66ad0b800ff1ec16c145df`
- `dev/probe/OriginalAccumulatedCapFingerIterationTarget.lean` — `e0e6489afccd1d1f72767b0b071663589bfceaffcf66ad0b800ff1ec16c145df`
- `dev/probe/OriginalAccumulatedCapFingerStepLiteral-001.json` — `a2e867d8e54391d9e5ddc3ed4ded5018eb62d62c4aa0d73561a3e69ce3d886b1`
- `dev/probe/OriginalAccumulatedCapFingerStepLiteral-001.log` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `dev/probe/OriginalAccumulatedCapFingerStepLiteral-001.olean` — `64fb17bda865348f7b23fa716db0439daea30a3d44f6a316c3938601e2c90327`
- `dev/probe/OriginalAccumulatedCapFingerStepLiteral-001.source.lean.txt` — `fa5aa55437155dd22ee055032b4ba19a363fc6c8f8cbb39deb4bd39b7a893b4d`
- `dev/probe/OriginalAccumulatedCapFingerStepLiteral.lean` — `fa5aa55437155dd22ee055032b4ba19a363fc6c8f8cbb39deb4bd39b7a893b4d`
- `dev/probe/OriginalAccumulatedCapFingerStepTarget-001.json` — `8fd7c4dbcc8d5415265262329967cae0a9ec81c9a1854710dfb4a18630a17251`
- `dev/probe/OriginalAccumulatedCapFingerStepTarget-001.log` — `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`
- `dev/probe/OriginalAccumulatedCapFingerStepTarget-001.olean` — `a7a083b5c0b187f96a2387cac5a0d74c27a4447e6b086d7870f0c44ffc4d8531`
- `dev/probe/OriginalAccumulatedCapFingerStepTarget-001.source.lean.txt` — `56d4d6db801dce94fb67c2224a705681e0b17069d2c197260abd05232a65b0fb`
- `dev/probe/OriginalAccumulatedCapFingerStepTarget.lean` — `56d4d6db801dce94fb67c2224a705681e0b17069d2c197260abd05232a65b0fb`
- `dev/probe/design_targets.py` — `dab2066881593e9fafd70cfa6d59309ccbdb60699612b5c387b36751e720e6a3`
- `dev/probe/freeze_phase1.py` — `61ed57973fe15ec38f7294cd7f579b470c7d978a919764ebf3dfcecd4d586756`
- `dev/probe/phase2/CapFingerTypes-003.sample.txt` — `2e6d05de63859b50e305dc6564e3d360820e31d4eea3194794fb6bf04bd85044`
- `dev/probe/phase2/CapFingerWindow-003.sample.txt` — `a5c96def497a7da9aa530ee7198759724ae4d407099c4a33ff74091f2d3098fe`
- `dev/probe/phase2/Finish.body.txt` — `054e62d688a4f1b2f222e51a6f5b68ac42585a675f388a2a211421ad6bba736b`
- `dev/probe/phase2/HANDOFF.md` — `d4f43ca1a881eeeefeab3e8c48ceb6759e53f9e2d07d1512b5c36a530e1178f3`
- `dev/probe/phase2/HANDOFF.sha256` — `6ca39d3b2f47d544f0a44555153ad21bfe7963cb4007ab5256e4d7ba9ec83736`
- `dev/probe/phase2/INITIAL_FILES.json` — `d8915fda4bd92e3956c02d523df008edc2a09b6680503e0085605058f18a2343`
- `dev/probe/phase2/MoveTypes.draft.txt` — `ddc77808437ead3dbb8853093a0ec524d1a4bf22c36adda96ce403ef93ff8e52`
- `dev/probe/phase2/Update.body.txt` — `8d8d3d1df200d330269b168154350cf9cc05f00e92b316126409ccb655d22a0e`
- `dev/probe/phase2/Update.header.txt` — `0205977d11829d0d69260a08033c05527d8a339189628a1dd32e1b707cf96650`
- `dev/probe/phase2/deliver.py` — `6d6fa7ddf5463b929eebece08411e7ddbc4e8f01adc03373262e48816b022101`
- `dev/probe/phase2/handoff-000.md` — `749d942d34749c5d6b406e9a1d5a7507d6e87e21bb90212d584091a23ecf1dae`
- `dev/probe/phase2/handoff-001.md` — `f21cab0e8586381cb80e1f6fdd8ec4cf299956636c2feedb0edc697c350597d5`
- `dev/probe/phase2/handoff-002.md` — `5be2838fce206025d3a0ef61efd2eb517bcbe0ef0aab520d3f9f473006c1caf6`
- `dev/probe/phase2/handoff-003.md` — `74c701ea6ada7bc39b7bdc3390d0ca48ebf58777c358d72b8b845b8798bb1c94`
- `dev/probe/phase2/handoff-004.md` — `2b01e99e4a5cfe2e5616af063254f1833f940d951cd57fc7d386e1bea886906a`
- `dev/probe/phase2/handoff-005.md` — `fd9c32e39139dc49be442623205af4b31e44da481cc9e62fcc5907b10aaa2ea0`
- `dev/probe/phase2/handoff-006.md` — `98bff55baaf59cfb4510ee9fdc25c08259be7862fd32926c020d743ca5881f30`
- `dev/probe/phase2/handoff-007.md` — `2bcbbb211e4b7a6ada2e366566d6f507c1f5bcb6fc9f25c9b8d0003a005b1ef8`
- `dev/probe/phase2/handoff-008.md` — `7feb9aa1734260f1c6d2a9a0b42b5292ef221830625a13f2609ac486a7d98d49`
- `dev/probe/phase2/handoff-009.md` — `b30c32d9556c3e3722fabdc8e691fc8e8f7eb006483f5bf176d6304115e04705`
- `dev/probe/phase2/handoff-010.md` — `7590a165e23c037c7376f2f9c155b8c5804dcbfb0919f5d29109fa1aa003a205`
- `dev/probe/phase2/handoff-011.md` — `53bc69c74f4bcf5f91fea8f0d2b3824240b1345353db87149a3514527ec2bb24`
- `dev/probe/phase2/handoff-before-final.md` — `15faa87fd46f515b5d251fb424fc1157e1b595d8d91939f914431c008dfb54f6`
- `dev/probe/phase2/initial_supplier_pins.json` — `69b0017dfda8dc3394a60eecb6237f23ae874799dc1a8aebbc9fbd51c66bbb66`
- `dev/probe/phase2/make_audits.py` — `6242f276fb1425b01ff7488cc3a333b690a0cb7406c643d7badda60f53ea9ad7`
- `dev/probe/phase2/make_window.py` — `f87044951baed8fd2114b65efbcbe3d123cc0125c7aaff828aef176f7153d567`
- `dev/probe/phase2/record_module.py` — `a1ce4d48a32d591625b2c9313d6bc8a0a9348eda5bf40e724cd614dd2b2ea7e0`
- `dev/probe/phase2/run_audits.py` — `a950637ce3e66aa20e87f7ecaa71fc380495946538b5994f8787f73bfb6935c9`
- `dev/probe/phase2/run_suppliers.py` — `87a6b0eb7dee15e71cfd3fff3edbcc1e3f0fcf5c50c559e9f61697c214b16573`
- `dev/probe/phase2/stage_next.py` — `dcec2a2734f7d4af524fbc7193068b2bd2a8becff05e9d1309ffe89a6a7cef5c`
- `dev/probe/probe.py` — `db0395586d275e5c5e85a9e91a940fdafe5489be1fae8a1452be0933722c2fa3`
- `environment/archive/bdb628cc331663d90c5e2240d9451bec1237c19c683724cca17d32992ddeecec.json` — `bdb628cc331663d90c5e2240d9451bec1237c19c683724cca17d32992ddeecec`
- `environment/archive/e21da316aa3e7e68f65e89e7cf82795de05fbb49ec14bffab3e27a828682b075.json` — `e21da316aa3e7e68f65e89e7cf82795de05fbb49ec14bffab3e27a828682b075`
- `environment/build.py` — `cc8227c4866850cc34fb638246c831ed4f67434ffff170114c96ed60c1aca557`
- `environment/environment.json` — `bdb628cc331663d90c5e2240d9451bec1237c19c683724cca17d32992ddeecec`
- `objects/CapFingerAudit.olean` — `c4de00a091c7d9453c07c538e8a181e8d6456c532254abf7b0b7ed8aa49dc867`
- `objects/CapFingerAuditConsumption.olean` — `a2a15e2c7a026fc2409c55b46b62eca562679ab8994b789b37fb6bcb40f66ce6`
- `objects/CapFingerAuditContracts.olean` — `b23c1f1134194ea1bc98c72f7ea3db86661070df630d8010544c6449ca6e7286`
- `objects/CapFingerAuditOwned.olean` — `57cef29bcac1c7e94576cec0c75208ead3c26f2f1c211815c54434c0d781a99b`
- `objects/CapFingerCore.olean` — `afb4d60df177aa4a1a6a07b90f8b33364d2e27b01d8223226a9a6d5e81fc9c4e`
- `objects/CapFingerFinish.olean` — `9ecdd1f352b4eeb52a414f7a0217f9e0e6d5057785073e28104bec4dda1e6c75`
- `objects/CapFingerFiniteWalk.olean` — `9bbfe313e08c346a1e9992dfc5a5dce60bef0957ea166c0c0aef70164730a142`
- `objects/CapFingerIteration.olean` — `c00121d65a25e4903b7beea2e455d5c13ff663f2bc7d3f1be1958406f5054505`
- `objects/CapFingerMain.olean` — `a9a254fa64f6282aa7de6daafc8eb4c896e79d28e8cafa797547f4c8189dee19`
- `objects/CapFingerTypes.olean` — `0b801c0884a390a39e75508326d5471048beb77a932052240ce00df31076c168`
- `objects/CapFingerUpdate.olean` — `eb648f70c166ef309339178cb6ceecf5c998a6cd73edef597cf210862c97b583`
- `objects/CapFingerWindow.olean` — `a2526e023cdda120fc6f7dd62c67e20d75b8d73ec2e61a1402aaffe7895e93a1`
- `objects/OriginalAccumulatedCapFingerIterationTarget.olean` — `cf190c4e2eaae4dc475e4dae07d716342f7548b97ef6dcc1237bbd111ead0b8c`
- `objects/OriginalAccumulatedCapFingerStepLiteral.olean` — `64fb17bda865348f7b23fa716db0439daea30a3d44f6a316c3938601e2c90327`
- `objects/OriginalAccumulatedCapFingerStepTarget.olean` — `a7a083b5c0b187f96a2387cac5a0d74c27a4447e6b086d7870f0c44ffc4d8531`
- `source/CapFingerAudit.lean` — `4c33aff9239e36bfcc142d34519704e642a142db5787c136ad99cd6362ec7405`
- `source/CapFingerAuditConsumption.lean` — `52f9a3b99b9848873266b5d0ba7b6c19a8d89cb558eeb8408b4735cbb98c8a79`
- `source/CapFingerAuditContracts.lean` — `9af104d889b7d3773c809e92b93f78f9de407d0456a519225dbaaa9e65e72319`
- `source/CapFingerAuditOwned.lean` — `a392365c563d6d852e2e741da2d80082cff73cdd9fc65b8a24c85b689bd9d85d`
- `source/CapFingerCore.lean` — `4d219a133e47e64f2fefd23ca6716f5d412f21a32b5b1ee01f42d57918ead345`
- `source/CapFingerFinish.lean` — `83b066ea9118f7d754d075b1b77ee9509d8208bdd30299a6d0bef1209e94128e`
- `source/CapFingerFiniteWalk.lean` — `dacbacd8ab0da6e380fc684a4b4a7f900c4a642911c43e64a75571f95c334904`
- `source/CapFingerIteration.lean` — `fef2f59ad7a27f902ce37a45b785d5c5e233d24c31efa0b2fb5f7bfc3ce936b9`
- `source/CapFingerMain.lean` — `eb061773318235601fe2f003c20c7fb6354301e9f17ff0cea2b5e708e4a6da9c`
- `source/CapFingerTypes.lean` — `c1c96ba98f7c22ad10ce215f768c2cc561e3b004de12647fb97ea4930053c194`
- `source/CapFingerUpdate.lean` — `518d972cee1e188e69095f0651faf1b9555c9cbbfc3ca2a12d020798c834d7d6`
- `source/CapFingerWindow.lean` — `a5f208744748d725b8011f3c675cf4a42c6e79413978a5ce4c9c81fa94f24665`
- `source/OriginalAccumulatedCapFingerIterationTarget.lean` — `e0e6489afccd1d1f72767b0b071663589bfceaffcf66ad0b800ff1ec16c145df`
- `source/OriginalAccumulatedCapFingerStepLiteral.lean` — `fa5aa55437155dd22ee055032b4ba19a363fc6c8f8cbb39deb4bd39b7a893b4d`
- `source/OriginalAccumulatedCapFingerStepTarget.lean` — `56d4d6db801dce94fb67c2224a705681e0b17069d2c197260abd05232a65b0fb`
- `verification_binder.py` — `09fc0c02328167f5605f8fcd0bd19df72843570ec1832fae2543ef573854907e`
