# Probe provenance: CL-RESUME-COMPACT-CHART-PIECE-COVER

Every probe run is kept as `build/probes/runs/NNN-<stem>.lean` and `.log`.
- The source snapshot is taken BEFORE the run.
- The last log line records `exit`, the watchdog `reason`, peak RSS and wall time.
- Runner: `build/probes/probe.py`, with the same `lean` and LEAN_PATH as `environment/build.py`, no receipt and no olean, and a 6 GiB / 240 s self-watchdog.
- The official `build.py` uses the consumer environment's own watchdog (5 GiB, 240 s); every official peak stayed below it.

| run | file | exit | peak | note |
|---|---|---|---|---|
| 001 | CompactChartPieceTarget | 0 | 3.85 GB | std3, zero warnings; byte-identical to the frozen official source (`CompactChartPieceTarget-001`) |
| 002 | CompactChartPiece | 0 | 3.89 GB | std3, zero warnings, first attempt; byte-identical to the official `CompactChartPiece-001` source |
| 003 | ConsumerJoint (`build/probes/ConsumerJoint.lean`) | 0 | 4.27 GB | diagnostic only (see below) |
| 004 | AuditCompactChartPiece | 0 | 4.59 GB | gate passes; byte-identical to the official `AuditCompactChartPiece-001` source |

- **Run 003.** My `CompactChartPiece` and root's frozen `LocalBranchTarget` load TOGETHER on root's consumer path. `ieChartCompactPieceCoverTarget_holds` applies with `g z = branchCoord T w b (re z, im z)` and root's `fSrc` membership shape.
  - The smoothness of that `g` is a hypothesis of the example, NOT proved here; root converts coordinates.
- No failed run. No write outside this scope.
