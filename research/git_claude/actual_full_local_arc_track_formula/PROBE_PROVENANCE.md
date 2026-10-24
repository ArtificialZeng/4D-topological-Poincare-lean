# Probe provenance: CL-RESUME-FULL-LOCAL-ARC-FORMULA

Every probe run is kept as `build/probes/runs/NNN-<stem>.lean` and `.log`.
- The source snapshot is taken BEFORE the run.
- The last log line records `exit`, the watchdog `reason`, peak RSS and wall time.
- Runner: `build/probes/probe.py`, with the same `lean` and LEAN_PATH as `environment/build.py`, no receipt and no olean, and a 6 GiB / 240 s self-watchdog.

| run | file | exit | peak | note |
|---|---|---|---|---|
| 001 | Defs (`build/probes/Defs.lean`) | 0 | 4.24 GB | diagnostic: `#print` of the ORIGINAL `localCoordinates`, `angleMap`, `polarMap`, `left/rightParameter`, `gap`, `graph` and its branch lemmas, `coefficient`, `retractionAmbient`, `homotopyAmbient`, `facePuncture`, and the attach/core-circle lemmas, so the target was written against the actual definitions |
| 002 | FullLocalArcTarget | 0 | 3.83 GB | std3, zero warnings; byte-identical to the frozen official source |
| 003 | FullLocalArc | 1 | 4.30 GB | parse errors: `σ` is a reserved token in this Mathlib (lines 117, 198); also three unused-`<;> ring` warnings |
| 004 | FullLocalArc | 1 | 4.30 GB | SAME source as `003`, a wasted rerun. My edit script never ran, because zsh aborted the whole command on an unmatched quote in a trailing `grep`. Recorded as a process error, with no new information |
| 005 | FullLocalArc | 1 | 4.32 GB | after renaming `σ → sg` and removing the `<;> ring` tails: three piece lemmas needed a final `ring` on one remaining goal. In `generic_track` the norm rewrites did not fire, because `simp` rewrote `max` inside the norms first |
| 006 | FullLocalArc | 1 | 4.32 GB | `generic_track` restructured (rewrite `max` first, explicit retraction `hR`): only the `hR` zero components remained, `(0 * (1/8)) • u = 0` after `smul_smul` |
| 007 | FullLocalArc | 0 | 4.33 GB | `hR` by `Prod.ext` with explicit `change` per component and `div_mul_cancel₀`; std3, zero warnings; byte-identical to the official `FullLocalArc-001` source |
| 008 | AuditFullLocalArc | 0 | 4.69 GB | gate passes; byte-identical to the official `AuditFullLocalArc-001` source |

- The frozen target was never changed. All failures were proof elaboration issues; none was a wrong formula.
- No write outside this scope.
