# Development probe provenance — CL-ACTUAL-SAME-FLOW-FIVED-PULLBACK

**None of these files is evidence.**
- Evidence is only the official `environment/build.py` receipts in `build/`. Every one exits 0:
  - `SameFlowFiveDPullbackTarget-001` and `OriginalFiveDPullbackTarget-001`;
  - `SameFlowPullback-001`;
  - `OriginalFiveDPullback-001`;
  - `GateSameFlowFiveDPullback-001`.
- Every probe ran the SAME `lean` binary and `LEAN_PATH` as `environment/environment.json`, through
  `dev-probe-runner.py` (240 s / 5 GiB self-watchdog). The probes wrote no receipts and no objects.

## Every run is preserved

The runner copies the source to `NNN-<stem>.lean` BEFORE running and writes the full original log to `NNN-<stem>.log`.
- All six runs are here unchanged; none is reconstructed.
- Results: 2 exited with errors, 4 exited 0. None was killed by a watchdog.
- No official `build.py` attempt failed.

| run | step | result (from the original log) |
|---|---|---|
| `001-A1` | API name probe | exit 0 (the `IsEmbedding.toHomeomorph` family exists) |
| `002-SF1` | same-flow helper | errors: a structure-instance parse error; 4 `linarith` failures, because the implicit `α`/`β` of `flowCollar_height` were not given |
| `003-SF1` | same | 1 parse error: `ω` is a reserved token as a binder name |
| `004-SF1` | same | **exit 0, zero warnings**. It equals `source/SameFlowPullback.lean` minus its module docstring |
| `005-OF1` | full original replay | **exit 0, zero warnings**, 4.79 GB, 75 s. It equals `source/OriginalFiveDPullback.lean` minus its module docstring |
| `006-GateSameFlowFiveDPullback` | strict gate with both raw consumers | exit 0, ALL58 (18 private or generated), std3. Byte-identical to `source/GateSameFlowFiveDPullback.lean` |

## How `OF1.lean` was produced

It was generated mechanically from the accepted `actual_original_radius_handle_square/source/HandleSquare.lean`
(`4afc1d6c1`). `build/REPLAY_DELTA.diff` is the complete diff of the proof bodies: three hunks.
1. `B₃` is added to the outer `refine`. It is the SAME `B₃` already obtained from the two-critical composition.
2. After the SAME `hnb`, two lines: `obtain ⟨Nb⟩ := hnb`, then the helper applied to that `B₃`/`Nb`.
3. The final conjunct exports `⟨Nb, hpb⟩` in place of `hnb`.

## Other files

- `gen_gate.py` generates the gate from `gate_body.txt`. It splices the FROZEN original target's own lines. The only
  change is that the bare `Nonempty (SameFlowFootprintPullback …)` becomes `∃ pb, …`, with the expanded content.
- `dev-probe-runner.py` is the runner (`probe.py` in scratch, with this scope's path).
