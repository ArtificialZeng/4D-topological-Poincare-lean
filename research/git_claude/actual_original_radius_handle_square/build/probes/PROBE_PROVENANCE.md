# Development probe provenance — CL-ACTUAL-ORIGINAL-RADIUS-HANDLE-SQUARE

**None of these files is evidence.**
- Evidence is only the official `environment/build.py` receipts in `build/`. Every one exits 0:
  - `OriginalCollaredHandleSquareTarget-001`;
  - `HandleSquare-001`;
  - `GateHandleSquare-001`.
- Every probe ran the SAME `lean` binary and `LEAN_PATH` as `environment/environment.json`, through
  `dev-probe-runner.py` (240 s / 5 GiB self-watchdog). The probes wrote no receipts and no objects.

## Every run is preserved

The runner copies the source to `NNN-<stem>.lean` BEFORE running and writes the full original log to `NNN-<stem>.log`.
- All three runs are here unchanged; none is reconstructed.
- No run failed and none was killed by a watchdog.
- No official `build.py` attempt failed.

| run | step | result (from the original log) |
|---|---|---|
| `001-HS1` | the proof: verbatim footprint replay, original-`κ₃` cone extension, whole attaching square | exit 0, zero warnings, 4.78 GB. It equals `source/HandleSquare.lean` minus its module docstring |
| `002-HS1ax` | 001 plus `#print axioms` | exit 0; std3 |
| `003-GateHandleSquare` | strict gate with the expanded raw consumer | exit 0, ALL17 (14 generated), std3. Byte-identical to `source/GateHandleSquare.lean` |

## How `HS1.lean` was produced

It was generated mechanically from the accepted `actual_open_collared_footprint/source/CollaredFootprint.lean`
(`3e4606bdd`):
- the preamble, with the namespace renamed to `Poincare4D.ActualOriginalRadiusHandleSquare`;
- the proof body, from the `intro` line to the open-footprint step, copied unchanged. `SUPPLIER_PINS.json` records
  the equal sha256 of that 246-line segment in both files;
- then the new original-`κ₃` handle extension, its boundary law, and the final `refine` in the new target's
  conjunct order.

## Other files

- `dev-probe-runner.py` is the runner (`probe.py` in scratch, with this scope's path).
- `gen_gate.py` generates the gate from `gate_body.txt`. It splices the FROZEN target's own lines, and inside the
  SAME `a₂`/`a₃`/`Q` group it appends only the `sameActualBaseAdjunction` content.
