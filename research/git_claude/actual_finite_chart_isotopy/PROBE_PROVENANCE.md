# Probe provenance — CL-ACTUAL-FINITE-CHART-ISOTOPY

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`.

Official builds:
- Target-001 and Raw-001 (freeze `c17b53fe3`): exit 0, zero warnings.
- Proof `ChartIsotopy`-001: exit 0, zero warnings, std3.
- **Gate-001**: exit 0, zero warnings. It is the accepted gate.
  - ALL6 (private 0, generated 0), closure 17,519, std3, 10 USES.
  - Imports are canonical code plus my sealed `ChartSupportedExtension*` only.
  - Root's `SupportedTranslation*` and the interior atlas are NOT imported.

| run | result | what failed / changed |
|---|---|---|
| 001-TargetProbe | exit 0, 0 warnings | The frozen Target |
| 002-M | exit 1 | Terminal stationarity: `rw [hstat]` motive error through the dependent membership proof |
| 003-M | exit 0, 0 warnings | `change` to the plain coordinate equality first; whole target, std3 |
| 004-GateProbe | exit 0 | The generated gate (no receipt): ALL6 |

- The official proof body is byte-identical to run 003-M. Only the module docstring was added.
- The official Target is byte-identical to run 001, and the official gate to run 004.
