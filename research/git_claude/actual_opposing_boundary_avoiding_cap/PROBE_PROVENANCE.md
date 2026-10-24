# Probe provenance: CL-RESUME-OPPOSING-BOUNDARY-AVOIDING-CAP

Probe runner `build/probes/probe.py`:
- same `lean` and LEAN_PATH as `environment/build.py`, no receipt and no olean, 6 GiB / 240 s self-watchdog;
- every run is archived as `build/probes/runs/NNN-<stem>.lean` and `.log`, with the source snapshot taken BEFORE the run.

| run | file | exit | peak | note |
|---|---|---|---|---|
| 001 | Feasibility | 1 | 3.09 GB | **failed**: import collision `ManifoldRelativeCompletion.EFour` (`CapPairingCompletionCharts` vs Codex-4's `NativeInteriorCharts`) under the Codex-4-first path, before the overlay |
| 002 | Defs | 1 | 4.29 GB | **failed**: name lookup only (`RelativeReplacement` is in `ManifoldRelativeImmersion`; `lChartedSpace` needs its full namespace) |
| 003 | Defs2 | 0 | 4.29 GB | printed `RelativeReplacement`, `NativeSelfTransverse`, `selfTriples` |
| 004 | BoundaryAvoidCapTarget | 0 | 4.30 GB | std3, zero warnings; byte-identical to the frozen official source |
| 005 | BoundaryAvoidCap | 0 | 4.34 GB | std3, first attempt; 2 `letI` style lints, then `set_option linter.style.haveILetI false` added (the only difference from the official source) |
| 006 | AuditBoundaryAvoidCap | 1 | 5.06 GB | **failed**: USES name `isCompact_Icc` should be the class field `CompactIccSpace.isCompact_Icc` |
| 007 | AuditBoundaryAvoidCap | 0 | 5.07 GB | gate passes; byte-identical to the official `AuditBoundaryAvoidCap-001` source |

## Environment diagnostics

These were run with plain `lean` subprocesses under each environment's LEAN_PATH via `build/diagnostics/run_side.py`, and later `environment/check_env.py`.
- They were NOT archived per run (an honest gap). Their sources are all kept in `build/diagnostics/`, and the conclusions are in `ENV_COMPATIBILITY.md` and `build/diagnostics/ENV_CHECK.txt`.
- The pre-freeze diagnostics, which all exited 0, 4–70 s:
  - `ClosureMine`, `ClosureC4` and `Closure_*`: module closures;
  - `DeclDump_*`: declarations of the colliding modules;
  - `Importers`, `Chain*`: import chains;
  - `SideMine`, `SideC4`, `Combined`: closure hash dumps.
- One further diagnostic **failed**: `Combined` under the my-path-first ordering hit the import collision `ProperCoreExtension.coreInPuncture`.
- The final `check_env.py` run: all 5 Lean runs exit 0, RESULT PASS.

No killed run was rerun unchanged. The frozen target was never changed. No write outside this scope.
