# Probe provenance — CL-ACTUAL-FINITE-CHART-SUPPORTED-EXTENSION

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`.

Official builds:
- Target-001 and Raw-001 (freeze `cccc6c563`): exit 0, zero warnings.
- Proof `ChartSupportedExtension`-001: exit 0, zero warnings, std3.
- **Gate-001**: exit 0, zero warnings. It is the accepted gate.
  - ALL14 (private 0, generated 1), closure 17,522, std3, 11 USES.
  - Imports are canonical only (Poincare4D/DG/Mathlib/core).
  - Root's GP-b `SupportedTranslation*` and the interior atlas are asserted NOT imported.

| run | result | what failed / changed |
|---|---|---|
| 001-TargetProbe | exit 0, 0 warnings | The frozen Target |
| 002-M | exit 1 | `maps_K`: `he ▸ hx` rewrote in the wrong direction |
| 003-M | exit 0, 0 warnings | Explicit `rw [he]`; whole target, std3 |
| 004-GateProbe | exit 0 | The generated gate (no receipt): ALL14 |

- The official proof body is byte-identical to run 003-M. Only the module docstring was added.
- The official Target is byte-identical to run 001, and the official gate to run 004.
