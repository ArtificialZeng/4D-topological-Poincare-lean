# Probe provenance: CL-RESUME-ORIGINAL-TORUS-COMPACT-INCIDENCE

Every probe run is kept as `build/probes/runs/NNN-<stem>.lean` and `.log`.
- The source snapshot is taken BEFORE the run.
- The last log line records `exit`, the watchdog `reason`, peak RSS and wall time.
- Runner: `build/probes/probe.py`, with the same `lean` and LEAN_PATH as `environment/build.py`, no receipt and no olean, and a 6 GiB / 240 s self-watchdog. The official builds use the consumer environment's watchdog (6 GiB, 240 s).

| run | file | exit | peak | note |
|---|---|---|---|---|
| 001 | OrigTorusIncTarget | 0 | 4.06 GB | std3, zero warnings; byte-identical to the frozen official source |
| 002 | OrigTorusInc | 1 | 4.07 GB | three issues: the unknown name `TorusNeighborhood.collarWidth_pos` (`collarWidth = 1/32`, so `norm_num` suffices), unbalanced parentheses in the torus witness, and one unused simp argument |
| 003 | OrigTorusInc | 0 | 4.07 GB | std3; one deprecation warning (`Set.mem_setOf_eq` → `Set.mem_ofPred_eq`) |
| 004 | OrigTorusInc | 0 | 4.07 GB | zero warnings; byte-identical to the official `OrigTorusInc-001` source |
| 005 | AuditOrigTorusInc | 1 | 4.79 GB | the required name is the field projection `ProperSpace.isCompact_closedBall`, not the alias `isCompact_closedBall` |
| 006 | AuditOrigTorusInc | 0 | 4.79 GB | gate passes; byte-identical to the official `AuditOrigTorusInc-001` source |

- The frozen target was never changed. No write outside this scope.
