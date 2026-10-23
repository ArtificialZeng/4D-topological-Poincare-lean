# Probe provenance — CL-ACTUAL-CORRECTED-MARK-SMOOTH-LIFT

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`.

Official builds:
- Target-001, Raw-001 and the proof `CorrectedMarkSmoothLift`-001: exit 0, zero warnings.
- **Gate-001**: exit 0 (ALL14, std3), but its root-exclusion substring `PeriodicBoundarySmooth` does NOT match root's
  actual parent-piece modules `BoundarySmoothPieces*`. So that one check was ineffective, though nothing from root was
  imported. The receipt is KEPT.
- **Gate-002**: the corrected substring `BoundarySmoothPieces`, with explicit labels; exit 0, ALL14, std3, zero
  warnings. This is the accepted gate.

The runner (`build/probes/probe.py`) uses the same `lean` and `LEAN_PATH` and archives every run in
`build/probes/runs/`; `finalize.py` added the module docstring.

| run | result | what failed / changed |
|---|---|---|
| 001-L | exit 0, 0 warnings | The whole proof, first try; std3 |
| 002-L | exit 0, 0 warnings | Module docstring (`finalize.py`) |

The official `CorrectedMarkSmoothLift` source is byte-identical to run 002-L.
