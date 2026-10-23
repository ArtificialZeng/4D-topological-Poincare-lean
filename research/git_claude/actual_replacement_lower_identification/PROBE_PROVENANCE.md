# Probe provenance (X3)

Every scratch run is archived in `build/probes/`: the `NNN-<stem>.lean` snapshot is taken BEFORE the run, plus the
`.log`. The runner `build/probes/probe.py` uses this scope's `lean`/`LEAN_PATH` (environment sha256 `3d831e54…`), writes
no receipts or objects, has an 8 GiB / 600 s self-watchdog, and logs `### scope=…` first.

| run | file | exit | what it checked / what failed | fix |
|---|---|---|---|---|
| 001 | Q1 | 1 | `adjunctionCell = adjunctionMk ∘ inl`; DG `isClosedEmbedding_adjunctionLower` needs a compact source and an injective attaching map (not used); `of_continuous_injective_isClosedMap`, `isClosed_sum_iff`, `isClosed_sigma_iff`, `isClosedEmbedding_subtypeVal`; `IsQuotientMap.isClosed_preimage` does not exist | used `.isCoinducing.isClosed_preimage` |
| 002 | Tools | 1 | `continuous_adjunctionLower`/`isQuotientMap_adjunctionMk` are unknown without `Attachment.Basic` | added the import |
| 003 | Tools | 0 | the closed-embedding tool | — |
| 004 | T (= frozen target) | 0 | the frozen statement, std3 | — |
| 005 | X3 (= generated proof) | 0 | the full proof, first try, zero warnings, 5.17 GB | — |
| 006 | Ret | 0 | the projection onto X1 | — |
| 007 | Gate | 0 | the all-owned gate | — |

**Official receipts**, all exit 0 with zero warnings:
- `ReplacementLowerIdentificationTarget-001` and `-Raw-001` (freeze `f79b47fba`);
- `ReplacementLowerTools-001`;
- `ReplacementLowerIdentification-001` (5.25 GB, 170 s);
- `ReplacementLowerIdentificationRetains-001`;
- `GateReplacementLowerIdentification-001`.

Every final receipt's `source_sha256` equals the committed source. No build was killed or failed.
