# Probe provenance — CL-ACTUAL-CLOSED-NORMAL-SEAM

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`.

Official builds:
- Target-001 and Raw-001 (freeze `46c9e9999`): exit 0, zero warnings.
- Proof `ClosedNormalSeam`-001: exit 0, zero warnings, std3.
- **Gate-001**: exit 0, zero warnings. It is the accepted gate.
  - ALL106 (private 0, generated 19), closure 17,330, std3, 47 USES, collaring-type names 0.
  - Only canonical suppliers are imported.
  - The STRICT `GlobalPlumbingSeam.isOpen_source`, `GlobalPlumbingSeamOpen.isOpenMap_seamMap` and
    `isOpenEmbedding_seamMap` are asserted absent from the producer closure.

The runner (`build/probes/probe.py`) uses the same `lean` and `LEAN_PATH` and archives every run in
`build/probes/runs/`, taking the snapshot BEFORE the run.

| run | result | what failed / changed |
|---|---|---|
| 001-TargetProbe | exit 1 | `Ambient` ambiguous (`KinkyPlumbing` vs `GlobalSelfPlumbing`); the extra open was removed |
| 002-TargetProbe | exit 0, 0 warnings | The frozen Target |
| 003-A | exit 0, 3 deprecation warnings | Pieces, continuity, injectivity, boundary law, ports, strict/boundary restrictions |
| 004-B | exit 0, 2 unused-simp-arg warnings | Deprecations fixed (`dite_eq_left/right`, `mem_ofPred_eq`); relative openness and `¬ IsOpen closedSource` |
| 005-M | exit 1 | Finite transport + main: `finite_high_coordinates` takes no `sign` argument |
| 006-M | exit 0, 0 warnings | Call sites fixed; unused simp args removed; whole target, std3 |
| 007-GateProbe | exit 0 | The generated gate (no receipt): ALL106 |

- The official proof body is byte-identical to run 006-M. Only the module docstring was added.
- The official Target is byte-identical to run 002, and the official gate to run 007.
