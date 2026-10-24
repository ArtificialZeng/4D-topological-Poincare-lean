# Probe provenance — CL-ACTUAL-CLOSED-READOUT-TRANSITIONS

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`.

Official builds:
- Target-001 and Raw-001 (freeze `bf94d26f3`): exit 0, zero warnings.
- Proof `ClosedReadoutTransitions`-001: exit 0, zero warnings, std3.
- **Gate-001**: exit 0, zero warnings. It is the accepted gate.
  - ALL19 (private 0, generated 2), closure 27,933, std3, 15 USES, collaring-type names 0.
  - It requires root's frozen `RegularBoundaryTarget` and my sealed `ClosedPortTransitions*` to be imported.
  - It enforces an EXACT whitelist of the 51 non-canonical sealed modules, each pinned with a matching receipt.
  - It asserts that root's exclusive proof assembly (`RegularBoundaryMain`/`Coordinates`/`Families`/`Seam`/`Audit`)
    is NOT imported.

The runner (`build/probes/probe.py`) uses the same `lean` and `LEAN_PATH` and archives every run in
`build/probes/runs/`, taking the snapshot BEFORE the run.

| run | result | what it checked |
|---|---|---|
| 001-TargetProbe | exit 0, 0 warnings | The frozen Target |
| 002-M | exit 0, 0 warnings | The whole proof, first try; std3 |
| 003-Imp | exit 0 | Diagnostic: list the 53 non-canonical imports (51 suppliers + 2 own) |
| 004-GateProbe | exit 0 | The generated gate (no receipt): ALL19 |

- The official proof body is byte-identical to run 002-M. Only the module docstring was added.
- The official Target is byte-identical to run 001, and the official gate to run 004.
