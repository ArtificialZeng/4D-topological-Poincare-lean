# LEAD-CX-HOLE-C final report — follow-up 1

Status: **DONE for the frozen (C′) leaf**.

`Poincare4D.IdealDesign.idealHoleC_holds : Poincare4D.IdealDesign.idealHoleCTarget` is proved with exactly the frozen type. `IdealHoleC-002` and `AuditIdealHoleC-002` both exit **0**. The exact target gate verifies that the target is from `IdealStepThreeTarget`, enumerates every constant of the 18 mathematical modules through `env.header.moduleData[i]!.constNames`, rejects axioms and unsafe/partial/implementedBy declarations, checks all axiom closures against `propext`, `Classical.choice`, `Quot.sound`, and follows owned auxiliary bodies to verify consumption of the actual `Poincare4D.RelLevelStages.relLevelPair_holds`.

`AuditHoleCInfrastructure-002` also exits **0**, checking **287 constants** in the 18 modules and the expected compact-quotient, quotient-chart, branch, smallness, and level-pair suppliers. The exact proof's printed axioms are precisely `[propext, Classical.choice, Quot.sound]`.

The result is the homeomorphism of the C and model quotients as pairs with their hole images, under the original frozen path-design/disk-family assumptions. The original four-dimensional Poincaré theorem remains **INCOMPLETE**. This report claims only (C′), not Step 3 as a whole or the original theorem.

## Assembly completed

1. `HoleCData`: `exists_holeCBase` chooses the common geometric margin, disk clearance, admissible upper bound, fixed continuous surjective factor, and singleton quotient chart. The factor is fixed before the tolerance. `exists_holeCData` supplies both ε/3 moduli and one common maximum depth for both faces and both smallness estimates. The four window nodes and `lo`, `delta`, `gamma`, `s` use the formulas in TASK.md; ordering, range, separation from 1, slope and numerical estimates are proved.
2. `HoleCFamily`: the explicit charts use the fixed quotient chart, with unit-torus sources, the quotient-ray formula, face/height/norm/tube/range bounds, and `Finite.equivFin` reindexing.
3. `HoleCDisjoint`: injectivity of the parametrization reduces chart intersections to equality of faces, sides, tubes and steps; the model disjointness and first-step port separation give pairwise disjointness. Inward points are in the interior of the C hole image; outward points are outside that closed image. Thus all charted tori miss its frontier.
4. `HoleCEstimates`: vertical, slab, apex, and near-face bounds are proved with the common moduli and ε/3 triangle estimates.
5. `HoleCClassCharts`: every nontrivial factor fibre is a single radial face class, at one ratio different from 1, contained in one model child tube. First-step coordinates lie in the required small level tube.
6. `HoleCAlternativeTools`: whole-fibre level inclusion and the collar smallness bound.
7. `HoleCAlternatives`: central fibres satisfy the first alternative, collar fibres the second, and fibres outside both windows miss every chart and have small diameter. There is no extra unproved class/chart hypothesis.
8. `IdealHoleC`: `holeC_levelCriterion` assembles all six hypotheses and reindexes them to `Fin n`; `idealHoleC_holds` supplies the actual criterion to the existing pair reduction and consumes `relLevelPair_holds`.

The accepted 11-module infrastructure and historical report are preserved; the previous partial documents are archived at `dev/REPORT-before-followup1.md` and `dev/HANDOFF-before-followup1.md`. All new assembly modules were officially compiled in order before work moved to the next module. `HANDOFF.md` was updated after every finished module.

## Official receipts

Every receipt's source snapshot, log and environment digest was rechecked. Every latest module receipt matches its final source and current object. Older receipts for IdealHoleC and the audit modules describe earlier snapshots and are superseded by their -002 receipts; those older snapshots/logs are preserved. Objects at the fixed objects/ path are overwritten by subsequent builds, so the old object digests are historical records. No watchdog kill occurred.

| Receipt | Exit | Source SHA-256 |
|---|---:|---|
| [build/AuditHoleCInfrastructure-001.json](build/AuditHoleCInfrastructure-001.json) | 0 | `5ef4a719d68eefe49b03a0d886bc8db49496d033bc441be5903d1686415c4b7d` |
| [build/AuditHoleCInfrastructure-002.json](build/AuditHoleCInfrastructure-002.json) | 0 | `e1301d4ffdcdd42f7bc0ad649ce4776bea297f5548ad603995f0b7a45fb3890f` |
| [build/AuditIdealHoleC-001.json](build/AuditIdealHoleC-001.json) | 1 | `c2ac376a9b448e305e5bf0d1d5fe76f9b38d0195127c6d76dda384bcdb420b51` |
| [build/AuditIdealHoleC-002.json](build/AuditIdealHoleC-002.json) | 0 | `fcdcec9708829116d7b014adfbb8237583ee65ea9b33014c9994e8cb9d3a5388` |
| [build/HoleCAlternativeTools-001.json](build/HoleCAlternativeTools-001.json) | 0 | `16631267c7bb2d36d9499f3c7f5358abe304bb747bc22c0a380ec4e2a5352076` |
| [build/HoleCAlternatives-001.json](build/HoleCAlternatives-001.json) | 0 | `f6e985a198b2da3a8e47b9723f2146efa96fe82a4d1dd77f6f96b48db7736fe2` |
| [build/HoleCClassCharts-001.json](build/HoleCClassCharts-001.json) | 0 | `578df16197da2af68fcf3f79cd8105a29baa96f4bb9f96facc84658534209deb` |
| [build/HoleCContinuity-001.json](build/HoleCContinuity-001.json) | 0 | `64fa2f6ad6632fbe808ddc23e846a206015da7adefed006e929694def77f7b4b` |
| [build/HoleCData-001.json](build/HoleCData-001.json) | 0 | `f7acc5fe0c7b64849da0d06edbbf3db3d78f93dad2fd1c8ba87dff36fbee3776` |
| [build/HoleCDisjoint-001.json](build/HoleCDisjoint-001.json) | 0 | `59bb24091250369e18dc4929f71ec726a0fc07658c8dfe273c5bcd0d40fcff64` |
| [build/HoleCEstimates-001.json](build/HoleCEstimates-001.json) | 0 | `f9169ae7a4bc1258f7ea201fbb3c26ff9fa256359ac2cf8f01fe92334d81ac4c` |
| [build/HoleCFamily-001.json](build/HoleCFamily-001.json) | 0 | `ffe13f735a8a5e051e15a5c22009c90d820a996a912e109fd55e79dad4854e6d` |
| [build/HoleCFibres-001.json](build/HoleCFibres-001.json) | 0 | `c1a26ad6877b776ee2ac1a42cc301201e113196a156c181e2206cf39ac62b919` |
| [build/HoleCFrontier-001.json](build/HoleCFrontier-001.json) | 0 | `433e1132cfdafbc6d93177b0b55bbe81bc6f7963341acefa66bd1e7d11c87c2c` |
| [build/HoleCGeometry-001.json](build/HoleCGeometry-001.json) | 0 | `083ca722040d5e051736d7011ae9a847af2564bea96bc467ca726288b712b769` |
| [build/HoleCIndex-001.json](build/HoleCIndex-001.json) | 0 | `ed741b0c42cce6e2a14c9f8d77ef30680f696e2b5c0f37d3312d0f8283ea8760` |
| [build/HoleCModel-001.json](build/HoleCModel-001.json) | 0 | `b65dc01e201c2f1c97a5a7d841c61e67f09441a14ee1b0b27bc87adebb172150` |
| [build/HoleCQuotient-001.json](build/HoleCQuotient-001.json) | 0 | `30f08cc21ab48cacf8e0f66715e99462410ee5ce2a32ad39200ba77ccafe01c7` |
| [build/HoleCSmallness-001.json](build/HoleCSmallness-001.json) | 0 | `06ff52072c185893516e11d78b1c6f8bad03d931fb813c6a1e08a32c1c5761f6` |
| [build/HoleCWindows-001.json](build/HoleCWindows-001.json) | 0 | `d6c9c688753eec99db7d061959ede460574be7006befcdeee6188a6928204f23` |
| [build/HoleCharts-001.json](build/HoleCharts-001.json) | 0 | `6709ed96d7a16df34eeade9a536af7ab600c90fc21b0eb29866c7d36342cb643` |
| [build/IdealHoleC-001.json](build/IdealHoleC-001.json) | 0 | `6e83d2ca40de0bd6638af8db0166399e4d6ae9d6dbca2daf3d1ca204bcf5e0c5` |
| [build/IdealHoleC-002.json](build/IdealHoleC-002.json) | 0 | `3127241e5db3f38b0ed1bb13d28fcb428475444e0595700cb38262317df51002` |

The sole failed official build is the historical `AuditIdealHoleC-001`, which correctly rejected the then-absent exact theorem. Its error was `Missing exact proof Poincare4D.IdealDesign.idealHoleC_holds; conditional infrastructure is insufficient`. The final -002 gate passes. All ten official builds in follow-up 1 exit 0.

## Probe archive and every failure

Probe results are iteration history, not official evidence. Each run preserves its source and full log. Run 001 was supplied before the first run.

| Run | Exit | Failure diagnosis or result |
|---|---:|---|
| [001-Imp](dev/probe/runs/001-Imp/log.txt) | 0 | Pass. |
| [002-HoleCQuotient](dev/probe/runs/002-HoleCQuotient/log.txt) | 1 | Unknown subtype/compact-preimage API. Fixed via domain restriction and CompactSpace on the core subtype. |
| [003-HoleCQuotient](dev/probe/runs/003-HoleCQuotient/log.txt) | 0 | Pass. |
| [004-HoleCWindows](dev/probe/runs/004-HoleCWindows/log.txt) | 0 | Pass. |
| [005-HoleCModel](dev/probe/runs/005-HoleCModel/log.txt) | 1 | The named argument a bound Iff.mp rather than a membership variable. Replaced with explicit membership proofs. |
| [006-HoleCModel](dev/probe/runs/006-HoleCModel/log.txt) | 0 | Pass. |
| [007-HoleCContinuity](dev/probe/runs/007-HoleCContinuity/log.txt) | 1 | Corrected Heine–Cantor API to IsCompact.uniformContinuousOn_of_continuous. |
| [008-HoleCContinuity](dev/probe/runs/008-HoleCContinuity/log.txt) | 1 | Gave max_eq_left/abs_nonneg the concrete real argument after simplification. |
| [009-HoleCSmallness](dev/probe/runs/009-HoleCSmallness/log.txt) | 1 | Local dependency HoleCContinuity.olean was not yet ready. Counted as a failed probe; subsequent dependent compiles waited. |
| [010-HoleCContinuity](dev/probe/runs/010-HoleCContinuity/log.txt) | 0 | Pass. |
| [011-HoleCSmallness](dev/probe/runs/011-HoleCSmallness/log.txt) | 1 | Corrected ContinuousOn.comp inner-function binder to f and made p explicit. |
| [012-HoleCSmallness](dev/probe/runs/012-HoleCSmallness/log.txt) | 1 | Replaced an ambiguous zero-ratio cast with an explicit rewrite. |
| [013-HoleCSmallness](dev/probe/runs/013-HoleCSmallness/log.txt) | 0 | Pass. |
| [014-IdealHoleC](dev/probe/runs/014-IdealHoleC/log.txt) | 0 | Pass. |
| [015-HoleCGeometry](dev/probe/runs/015-HoleCGeometry/log.txt) | 1 | Exposed the function application under preimage membership with change. |
| [016-HoleCGeometry](dev/probe/runs/016-HoleCGeometry/log.txt) | 0 | Pass. |
| [017-HoleCFibres](dev/probe/runs/017-HoleCFibres/log.txt) | 0 | Pass. |
| [018-HoleCFrontier](dev/probe/runs/018-HoleCFrontier/log.txt) | 1 | Made ambient/subtype membership and the equality rewrite explicit. |
| [019-HoleCFrontier](dev/probe/runs/019-HoleCFrontier/log.txt) | 0 | Pass. |
| [020-HoleCIndex](dev/probe/runs/020-HoleCIndex/log.txt) | 0 | Pass. |
| [021-AuditHoleCInfrastructure](dev/probe/runs/021-AuditHoleCInfrastructure/log.txt) | 0 | Pass. |
| [022-HoleCData](dev/probe/runs/022-HoleCData/log.txt) | 1 | Structure literal continuation indentation was rejected. Put the opening brace on its own line. |
| [023-HoleCData](dev/probe/runs/023-HoleCData/log.txt) | 0 | Pass. |
| [024-HoleCData](dev/probe/runs/024-HoleCData/log.txt) | 0 | Pass. |
| [025-HoleCFamily](dev/probe/runs/025-HoleCFamily/log.txt) | 1 | Lean omitted an unused B parameter from face_level_ne. Called it with explicit e rather than B field notation. |
| [026-HoleCFamily](dev/probe/runs/026-HoleCFamily/log.txt) | 0 | Pass. |
| [027-HoleCDisjoint](dev/probe/runs/027-HoleCDisjoint/log.txt) | 1 | Added Boolean if reductions and explicit model membership types before the face/tube rewrites. |
| [028-HoleCDisjoint](dev/probe/runs/028-HoleCDisjoint/log.txt) | 1 | Duplicate of 027: a Python patch command failed with SyntaxError, so the following probe used unchanged source. No job was killed. The patch was then corrected and 029 passed. |
| [029-HoleCDisjoint](dev/probe/runs/029-HoleCDisjoint/log.txt) | 0 | Pass. |
| [030-HoleCEstimates](dev/probe/runs/030-HoleCEstimates/log.txt) | 0 | Pass. |
| [031-HoleCClassCharts](dev/probe/runs/031-HoleCClassCharts/log.txt) | 1 | Opened tubeChart_mem_levelTube and supplied the lifted face points explicitly to branchWh_holds. |
| [032-HoleCClassCharts](dev/probe/runs/032-HoleCClassCharts/log.txt) | 0 | Pass. |
| [033-HoleCAlternativeTools](dev/probe/runs/033-HoleCAlternativeTools/log.txt) | 1 | Changed the plFun equality to the definitionally equal window equality before rewriting. |
| [034-HoleCAlternativeTools](dev/probe/runs/034-HoleCAlternativeTools/log.txt) | 0 | Pass. |
| [035-HoleCAlternatives](dev/probe/runs/035-HoleCAlternatives/log.txt) | 0 | Pass. |
| [036-IdealHoleC](dev/probe/runs/036-IdealHoleC/log.txt) | 1 | Pairwise indices are implicit; corrected the application. Used simp for the beta-reduced Fin reindexing. |
| [037-IdealHoleC](dev/probe/runs/037-IdealHoleC/log.txt) | 0 | Pass. |

There were 16 failed probe compiles in total and one failed official build. No module exhausted either strike cap. The patch-command SyntaxError preceding run 028 is recorded above; it changed no source. `dev/probe/Info.lean` remains an unused, uncompiled query scratch file.

## Final integrity and boundaries

[VERIFICATION.json](VERIFICATION.json) records the checked final receipts, source/object hashes, audit counts, and exact target. `SHA256SUMS` hashes every file in the scope except itself, including this report and the final handoff. The lead-supplied `HoleCharts.lean` and the environment remain unchanged. All writes stayed in the assigned scope. No Git state change, dependency rebuild, install, toolchain/configuration edit, sub-agent or session-control operation was performed.

Open points for the frozen C′ target: **none**. The original theorem remains incomplete.
