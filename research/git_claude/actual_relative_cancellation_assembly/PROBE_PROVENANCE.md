# Probe provenance (CL-ACTUAL-RELATIVE-CANCELLATION-ASSEMBLY)

Every scratch run is archived in `build/probes/`: the snapshot is taken BEFORE the run, plus the `.log`. The runner
`build/probes/probe.py` uses this scope's `lean`/`LEAN_PATH` (environment sha256 `7873546a…`), writes no receipts or
objects, has an 8 GiB / 600 s self-watchdog, and logs `### scope=…` first. Runs 001–008 of the X3 probe directory
(`pre`-scope API queries for `SublevelSpace` / `collarDrop_of_le`) are recorded in X3's provenance; query `008-Q2` there
was made for this task.

| run | file | exit | what it checked / what failed | fix |
|---|---|---|---|---|
| 001 | T (= frozen target) | 0 | the frozen statement, std3 | — |
| 002 | Asm (= generated proof) | 1 | ONE error: `rw [K.symm_apply_apply] at h1` did not match. `x : X` and `K`'s domain `↥S` are only definitionally equal | the term `(congrArg Subtype.val (K.symm_apply_apply x)).symm.trans (hKEi (K x) _)` |
| 003 | Asm | 0 | the full proof, zero warnings, 5.25 GB | — |
| 004 | Ret | 0 | the projection onto root's frozen X4a | — |
| 005 | Gate | 0 | the all-owned gate | — |

**Official receipts**, all exit 0 with zero warnings:
- `RelativeCancellationAssemblyTarget-001` and `-Raw-001` (freeze `d4f192524`);
- `RelativeCancellationAssembly-001` (5.32 GB, 173 s);
- `RelativeCancellationAssemblyRetains-001`;
- `GateRelativeCancellationAssembly-001`.

Every `source_sha256` equals the committed source. No build was killed or failed.
