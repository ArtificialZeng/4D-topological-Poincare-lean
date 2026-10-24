# Probe provenance: CL-RESUME-C3-TERMINAL-NEGATIVE-BOUNDARY

Every probe run is kept, failed ones included, as `build/probes/runs/NNN-<stem>.lean` and `.log`.
- The source snapshot is taken BEFORE the run.
- The last log line records `exit`, the watchdog `reason`, peak RSS and wall time.
- Runner: `build/probes/probe.py`, with the same `lean` and LEAN_PATH as `environment/build.py`, no receipt and no olean, and a 6 GiB / 240 s self-watchdog. No raised-limit copy was used in this task.

| run | file | exit | peak | note |
|---|---|---|---|---|
| 001 | C3TerminalNegBoundaryTarget | 1 | 4.06 GB | clause 1: `(lChartDiffeo …).toPartialEquiv.symm` lacked the `ChartedSpace (EuclideanHalfSpace 4) ieSet` instance; fixed by `letI := lChartedSpace …` before `∀ r` |
| 002 | C3TerminalNegBoundaryTarget | 0 | 4.06 GB | std3; byte-identical to the frozen official source (`C3TerminalNegBoundaryTarget-001`) |
| 003 | C3TerminalNegBoundary | 1 | 4.12 GB | only two errors: unknown `right_mem_Iic` / `left_mem_Ici` under `open Set`; replaced by `mem_Iic.mpr le_rfl` / `mem_Ici.mpr le_rfl` |
| 004 | C3TerminalNegBoundary | 0 | 4.12 GB | std3, zero warnings; byte-identical to the official `C3TerminalNegBoundary-001` source |
| 005 | AuditC3TerminalNegBoundary | 0 | 4.79 GB | gate passes (46 owned declarations, 17 USES, 3 forbidden names unused, SUPPLIED ×2) |
| 006 | AuditC3TerminalNegBoundary | 0 | 4.80 GB | adds the `in-environment` and `INDEX-WITNESS` disclosure lines; byte-identical to the official `AuditC3TerminalNegBoundary-001` source |

- The contract's derivative assertion was not changed. Lean accepted the frozen values `(3/32, 3/32)` and `(0, -(5/4) i)` on the first proof run whose only errors were the two lemma names above.
- No write outside this scope.
