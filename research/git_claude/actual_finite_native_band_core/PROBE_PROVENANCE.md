# Probe provenance — CL-ACTUAL-FINITE-NATIVE-BAND-CORE

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`.

**Runner.** `build/probes/probe.py`: the same `lean` and `LEAN_PATH` as `environment/environment.json` (root
`d08bf1215`'s path verbatim, own objects and my `06f377a51` objects prepended), a 240 s / 6 GiB self-watchdog, and no
receipts. Every run is archived before it starts.

**Official builds** (all exit 0, zero warnings, std3):
- Target-001 and Raw-001 (freeze `a7752ceb1`, committed BEFORE the proof).
- Proof `FiniteNativeBandCore`-001.
- **Gate-001**, the accepted gate:
  - ALL9 (private 0, generated 2);
  - closure 86,290; 11 direct USES;
  - `specializes_single_band` is std3 as well;
  - per the efficiency clause, no import whitelist or census.

| run | result | what failed / changed |
|---|---|---|
| 001-TargetProbe | exit 1 | `loopCircle` unknown, because `DifferentialGeometry.Topology` was not opened. The `open` was added. |
| 002-TargetProbe | exit 0, 0 warnings | The draft Target. The official Target is byte-identical. |
| 003-M | exit 1 | `σ` is a reserved Mathlib notation token, so it cannot name the merged index type. Renamed `Idx`. |
| 004-M | exit 0, 0 warnings, std3, no `sorryAx` | Whole target, `specializes_single_band` and `exact_consumer`. The official proof is byte-identical. |
| 005-GateProbe | exit 0 | The generated gate (no receipt). The official gate is byte-identical. |

No run was deleted.
