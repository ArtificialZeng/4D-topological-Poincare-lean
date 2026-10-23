# Development probe provenance — CL-ACTUAL-MODEL-FIVED-COLLAR

**None of these files is evidence.**
- Evidence is only the official `environment/build.py` receipts in `build/`. Every one exits 0:
  - `ModelFiveDCollarTarget-001`;
  - `MobiusCollar-001`;
  - `ModelFiveDCollar-001`;
  - `GateModelFiveDCollar-001`.
- Every probe ran the SAME `lean` binary and `LEAN_PATH` as `environment/environment.json`, through
  `dev-probe-runner.py` (240 s / 5 GiB self-watchdog). The probes wrote no receipts and no objects.

## Every run is preserved

The runner copies the source to `NNN-<stem>.lean` BEFORE running and writes the full original log to `NNN-<stem>.log`.
- All 15 runs are here unchanged; none is reconstructed.
- Results: 8 exited with errors, 7 exited 0. None was killed by a watchdog.
- No official `build.py` attempt failed.

| run | step | result (from the original log) |
|---|---|---|
| `001-M1` | Möbius flow algebra, flow, time-function definitions | 2 errors: a `flow_one` simp shape (`?a * 1`); a `field_simp` remainder in the `kap` cocycle. 1 unused-variable lint |
| `002-M1` | same | exit 0, **with 2 unused-variable lints** (`hu'`, `p`). Not a clean pass |
| `003-M1` | literal-set characterization, scaling law | 2 errors: `field_simp` remainders in `HH_mψ` and `WW_flow` |
| `004-M1` | same | exit 0, zero warnings |
| `005-M1` | bounds, flow continuity, frontier characterization | 2 errors: `ContinuousAt.comp` unification (inner function not inferred) |
| `006-M1` | same | exit 0, zero warnings |
| `007-M1` | the bicollar theorem | many errors: missing opens (`Opens`, `cellBoundaryInclusion`) and their cascades; beta-unreduced face goals; 1 subset-notation lint |
| `008-M1` | same | 2 errors: the subset argument of `ContinuousOn.mono` mis-inferred |
| `009-M1` | same | 1 error: a wrong projection of the `V` membership |
| `010-M1` | same | **exit 0, zero warnings**. It equals `source/MobiusCollar.lean` minus its module docstring |
| `011-M1ax` | 010 plus `#print axioms` | exit 0; std3 |
| `012-P1` | producer: the frozen target from the core | exit 0; std3. It equals `source/ModelFiveDCollar.lean` minus the docstrings and the final `#print axioms` |
| `013-GateModelFiveDCollar` | gate | 1 error: dot-notation `V.isOpen.isOpenMap_subtypeVal` resolved through the unfolded `IsOpen`. **The audit THREW on the resulting `sorryAx`**, as designed |
| `014-GateModelFiveDCollar` | gate | 1 error: `IsOpen.isOpenMap_subtypeVal` is not the current name. The audit threw again |
| `015-GateModelFiveDCollar` | gate | exit 0, ALL112 (36 private or generated), std3. Byte-identical to `source/GateModelFiveDCollar.lean` |

`dev-probe-runner.py` is the runner (`probe.py` in scratch, with this scope's path).
