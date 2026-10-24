# Probe provenance: CL-RESUME-CHILD-COMPACT-PIECE-COVER

Every probe run is kept as `build/probes/runs/NNN-<stem>.lean` and `.log`.
- The source snapshot is taken BEFORE the run.
- The last log line records `exit`, the watchdog `reason`, peak RSS and wall time.
- Runner: `build/probes/probe.py`, with the same `lean` and LEAN_PATH as `environment/build.py`, no receipt and no olean, and a 6 GiB / 240 s self-watchdog.

| run | file | exit | peak | note |
|---|---|---|---|---|
| 001 | ChildPieceCoverTarget | 0 | 4.05 GB | std3, but one unused-binder warning (`∃ hy : (y, 0) ∈ blockSrc i`); that clause became a conjunction |
| 002 | ChildPieceCoverTarget | 0 | 4.05 GB | zero warnings; byte-identical to the frozen official source (`ChildPieceCoverTarget-001`) |
| 003 | ChildPieceCover | 0 | 4.09 GB | std3; ONE warning: `hT` unused in `local_piece`, renamed `_hT` |
| 004 | ChildPieceCover | 0 | 4.08 GB | zero warnings; byte-identical to the official `ChildPieceCover-001` source |
| 005 | AuditChildPieceCover | 0 | 4.81 GB | gate passes with SUPPLIED ×2 |
| 006 | ChildPieceCover | 0 | 4.09 GB | adds the separately named sub-producers `childLocalPieceTarget_holds` and `childCompactPieceCoverTarget_holds`; zero warnings; byte-identical to the official `ChildPieceCover-002` source |
| 007 | AuditChildPieceCover | 0 | 4.81 GB | gate with SUPPLIED ×4 (both sub-targets too); byte-identical to the official `AuditChildPieceCover-001` source |

- **Receipts.** `ChildPieceCover-001` (from run 004) is SUPERSEDED by `ChildPieceCover-002`. The proofs are the same; 002 only adds the two named sub-producers. The committed `objects/ChildPieceCover.olean` is 002's. 001's receipt and source snapshot are kept as history.
- No proof attempt failed. No write outside this scope.
