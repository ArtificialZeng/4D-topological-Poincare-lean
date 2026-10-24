# Probe provenance: CL-RESUME-JUNCTION-OUTSIDE-COVER

Every probe run is kept as `build/probes/runs/NNN-<stem>.lean` and `.log`.
- The source snapshot is taken BEFORE the run.
- The last log line records `exit`, the watchdog `reason`, peak RSS and wall time.
- Runner: `build/probes/probe.py`, with the same `lean` and LEAN_PATH as `environment/build.py`, no receipt and no olean, and a 6 GiB / 240 s self-watchdog.
- The official builds use the environment's watchdog (5 GiB, 240 s); every official peak stayed below it.

| run | file | exit | peak | note |
|---|---|---|---|---|
| 001 | Defs (`build/probes/Defs.lean`) | 0 | 4.02 GB | diagnostic: the defining modules of `jChart`, `jChart_parent`, `loop_lift` (`JunctionChart`), `jWC_out` (`JunctionOpen`), `jDisk_jOut` (`JunctionFormula`), `cdisk_out` (`JunctionDisk`), `outsideArcFormula_holds` (`SeamFormula`), `jTau` (`JunctionTarget`); all in the COMMITTED `claude/…/actual_three_stage_smooth_atlas` |
| 002 | JunctionOutsideTarget | 0 | 4.02 GB | std3, zero warnings; byte-identical to the frozen official source |
| 003 | Shape (`build/probes/Shape.lean`) | 0 | 4.02 GB | diagnostic: the target plus two `rfl` examples, showing the junction `fSrc` is `jSW T w j` and `fVal ∘ fMap` is `jChart T w j` |
| 004 | JunctionOutside | 1 | 4.08 GB | one error: `congrArg Prod.snd hpc` left `(↑o.1, ↑o.2).2` unreduced, so the rewrite found no pattern. Fixed by giving `hp1`/`hp2` the explicit types `(o.1 : ℂ) = _` and `(o.2 : ℂ) = _` |
| 005 | JunctionOutside | 0 | 4.07 GB | std3, zero warnings; byte-identical to the official `JunctionOutside-001` source |
| 006 | AuditJunctionOutside | 0 | 4.77 GB | gate passes; byte-identical to the official `AuditJunctionOutside-001` source |

- The frozen target was never changed. No write outside this scope.
- Codex-2's uncommitted `JunctionEndpointReadout.lean` was READ, for orientation only. It is not on my path and not a dependency; the gate confirms `endpoint_readout` is not in the environment.
