# LEAD-CX-COMPACT-CARRIER

Status — AUTHOR_VERIFIED. Items 1–3 complete. Independent mathematical review pending.

## Proved

`Poincare4D.CompactCarrierStage.compactCarrierStageTarget_holds : compactCarrierStageTarget`.

For any original realization R and compact subset Z of its actual capped cylinder, Z admits a closed embedding into one original finite source stage, with the exact original realization point formula. The target uses the same Type-0 binders and instances as `OriginalRealization` and the sole additional hypothesis `IsCompact Z`.

## Official receipts

| Module | Official receipt | Exit |
|---|---|---|
| CompactCarrierTarget | build/CompactCarrierTarget-001.json | 0 |
| CompactCarrierProof | build/CompactCarrierProof-001.json | 0 |
| AuditCompactCarrier | build/AuditCompactCarrier-001.json | 0 |

Current source, snapshot, log and object hashes match all receipts. The target matches `TARGET_FREEZE.sha256`.

## Audit and attempts

The throwing audit passed exact type, all 5 owned constants including generated constants, safety and std3 checks, and the explicit 55,568-constant closure walk. The walk throws on unknown constants and rejects nonstandard axioms. Exactly 3 allowed axioms were reached. Probe 012 confirms zero audit-module declarations.

Official builds 3, official failures 0. Author probes 10, successes 8, failures 2. The failed name probe 005 and failed proof probe 006 have corrected successful reruns. All runs stayed within the resource caps. Details are in REPORT.md.

## Source SHA-256

- `source/AuditCompactCarrier.lean` — `f678c8c343b4a9dd08b75cc7ed852630715ad5f51052422ad083f6153e503619`
- `source/CompactCarrierProof.lean` — `b3fd68f6266b9945a7295c1610f4f3d70730787012b55a69e26f6c19532b6cc9`
- `source/CompactCarrierTarget.lean` — `8a53ce091b8d59183aaa78392496f2253669d7a54c2d78e05a5bfb7999f7a151`

## Complete artifact inventory

Every author-created file is hashed in `ARTIFACTS.sha256`, including this handoff. The inventory excludes itself. Prepared environment files, the existing probe runner, Imp source and runs 001–002 are outside the author-created inventory.

The original theorem `poincare_4d_topological` remains INCOMPLETE.
