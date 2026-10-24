# Probe provenance: CL-RESUME-ORIGINAL-OPPOSING-BOUNDARY-CURVE

Every probe run is kept as `build/probes/runs/NNN-<stem>.lean` and `.log`.
- The source snapshot is taken BEFORE the run.
- The last log line records `exit`, the watchdog `reason`, peak RSS and wall time.
- Runner: `build/probes/probe.py`, with the same `lean` and LEAN_PATH as `environment/build.py`, no receipt and no olean, and a 6 GiB / 240 s self-watchdog.

| run | file | exit | peak | note |
|---|---|---|---|---|
| 001 | OppBoundaryTarget | 0 | 4.03 GB | std3, zero warnings; byte-identical to the frozen official source |
| 002 | OppBoundary | 0 | 4.08 GB | std3, zero warnings, first attempt; byte-identical to the official `OppBoundary-001` source |
| 003 | AuditOppBoundary | 0 | 4.79 GB | gate passes; byte-identical to the official `AuditOppBoundary-001` source |

- No failed run. The frozen target was never changed. No write outside this scope.
