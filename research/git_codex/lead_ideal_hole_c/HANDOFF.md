# LEAD-CX-HOLE-C checkpoint — follow-up 1

Status: DONE for the frozen (C′) leaf. The original theorem remains INCOMPLETE.

Last checkpoint: DONE: IdealHoleC-002 and AuditIdealHoleC-002 exit 0. Exact frozen type and actual relLevelPair_holds consumption verified; 18 modules / 287 constants / standard three axioms.

The accepted prior report and handoff are preserved in `dev/REPORT-before-followup1.md` and `dev/HANDOFF-before-followup1.md`. The follow-up requires continued assembly, without stopping merely for length or an unassembled obligation.

## Official receipts

| Receipt | Exit |
|---|---:|
| `build/AuditHoleCInfrastructure-001.json` | 0 |
| `build/AuditHoleCInfrastructure-002.json` | 0 |
| `build/AuditIdealHoleC-001.json` | 1 |
| `build/AuditIdealHoleC-002.json` | 0 |
| `build/HoleCAlternativeTools-001.json` | 0 |
| `build/HoleCAlternatives-001.json` | 0 |
| `build/HoleCClassCharts-001.json` | 0 |
| `build/HoleCContinuity-001.json` | 0 |
| `build/HoleCData-001.json` | 0 |
| `build/HoleCDisjoint-001.json` | 0 |
| `build/HoleCEstimates-001.json` | 0 |
| `build/HoleCFamily-001.json` | 0 |
| `build/HoleCFibres-001.json` | 0 |
| `build/HoleCFrontier-001.json` | 0 |
| `build/HoleCGeometry-001.json` | 0 |
| `build/HoleCIndex-001.json` | 0 |
| `build/HoleCModel-001.json` | 0 |
| `build/HoleCQuotient-001.json` | 0 |
| `build/HoleCSmallness-001.json` | 0 |
| `build/HoleCWindows-001.json` | 0 |
| `build/HoleCharts-001.json` | 0 |
| `build/IdealHoleC-001.json` | 0 |
| `build/IdealHoleC-002.json` | 0 |

## Failure counters

| Module | Official failures | Probe failures |
|---|---:|---:|
| `AuditHoleCInfrastructure` | 0 | 0 |
| `AuditIdealHoleC` | 1 | 0 |
| `HoleCAlternativeTools` | 0 | 1 |
| `HoleCAlternatives` | 0 | 0 |
| `HoleCClassCharts` | 0 | 1 |
| `HoleCContinuity` | 0 | 2 |
| `HoleCData` | 0 | 1 |
| `HoleCDisjoint` | 0 | 2 |
| `HoleCEstimates` | 0 | 0 |
| `HoleCFamily` | 0 | 1 |
| `HoleCFibres` | 0 | 0 |
| `HoleCFrontier` | 0 | 1 |
| `HoleCGeometry` | 0 | 1 |
| `HoleCIndex` | 0 | 0 |
| `HoleCModel` | 0 | 1 |
| `HoleCQuotient` | 0 | 1 |
| `HoleCSmallness` | 0 | 3 |
| `HoleCWindows` | 0 | 0 |
| `HoleCharts` | 0 | 0 |
| `IdealHoleC` | 0 | 1 |

## Final source hashes at this checkpoint

| Source | SHA-256 |
|---|---|
| `source/AuditHoleCInfrastructure.lean` | `e1301d4ffdcdd42f7bc0ad649ce4776bea297f5548ad603995f0b7a45fb3890f` |
| `source/AuditIdealHoleC.lean` | `fcdcec9708829116d7b014adfbb8237583ee65ea9b33014c9994e8cb9d3a5388` |
| `source/HoleCAlternativeTools.lean` | `16631267c7bb2d36d9499f3c7f5358abe304bb747bc22c0a380ec4e2a5352076` |
| `source/HoleCAlternatives.lean` | `f6e985a198b2da3a8e47b9723f2146efa96fe82a4d1dd77f6f96b48db7736fe2` |
| `source/HoleCClassCharts.lean` | `578df16197da2af68fcf3f79cd8105a29baa96f4bb9f96facc84658534209deb` |
| `source/HoleCContinuity.lean` | `64fa2f6ad6632fbe808ddc23e846a206015da7adefed006e929694def77f7b4b` |
| `source/HoleCData.lean` | `f7acc5fe0c7b64849da0d06edbbf3db3d78f93dad2fd1c8ba87dff36fbee3776` |
| `source/HoleCDisjoint.lean` | `59bb24091250369e18dc4929f71ec726a0fc07658c8dfe273c5bcd0d40fcff64` |
| `source/HoleCEstimates.lean` | `f9169ae7a4bc1258f7ea201fbb3c26ff9fa256359ac2cf8f01fe92334d81ac4c` |
| `source/HoleCFamily.lean` | `ffe13f735a8a5e051e15a5c22009c90d820a996a912e109fd55e79dad4854e6d` |
| `source/HoleCFibres.lean` | `c1a26ad6877b776ee2ac1a42cc301201e113196a156c181e2206cf39ac62b919` |
| `source/HoleCFrontier.lean` | `433e1132cfdafbc6d93177b0b55bbe81bc6f7963341acefa66bd1e7d11c87c2c` |
| `source/HoleCGeometry.lean` | `083ca722040d5e051736d7011ae9a847af2564bea96bc467ca726288b712b769` |
| `source/HoleCIndex.lean` | `ed741b0c42cce6e2a14c9f8d77ef30680f696e2b5c0f37d3312d0f8283ea8760` |
| `source/HoleCModel.lean` | `b65dc01e201c2f1c97a5a7d841c61e67f09441a14ee1b0b27bc87adebb172150` |
| `source/HoleCQuotient.lean` | `30f08cc21ab48cacf8e0f66715e99462410ee5ce2a32ad39200ba77ccafe01c7` |
| `source/HoleCSmallness.lean` | `06ff52072c185893516e11d78b1c6f8bad03d931fb813c6a1e08a32c1c5761f6` |
| `source/HoleCWindows.lean` | `d6c9c688753eec99db7d061959ede460574be7006befcdeee6188a6928204f23` |
| `source/HoleCharts.lean` | `6709ed96d7a16df34eeade9a536af7ab600c90fc21b0eb29866c7d36342cb643` |
| `source/IdealHoleC.lean` | `3127241e5db3f38b0ed1bb13d28fcb428475444e0595700cb38262317df51002` |

REPORT.md SHA-256: `0e249de8829b6fa6a7a867870705f9a888c98f63f58eb2ecb7041dbcf1914fa1`.

Open points: none for idealHoleCTarget after the exact gate passes. This leaf does not complete the original theorem.

All scope files, including this handoff, are hashed by `SHA256SUMS` (the inventory itself is excluded to avoid self-reference).
