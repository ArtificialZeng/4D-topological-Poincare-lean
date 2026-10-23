# Probe provenance — CL-ACTUAL-CLOSED-PORT-TRANSITIONS

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`.

Official builds:
- Target-001 and Raw-001 (freeze `de404b1f2`): exit 0, zero warnings.
- Proof `ClosedPortTransitions`-001: exit 0, zero warnings, std3.
- **Gate-001**: exit 0, zero warnings. It is the accepted gate.
  - ALL35 (private 0, generated 6), closure 43,739, std3, 30 USES, collaring-type names 0.
  - It asserts my sealed `CorrectedSeamSmoothPieces*` and root's sealed `BoundarySmoothPieces*` are imported.
  - It asserts root's seam-rank, concave-collar, boundary-piece immersion, interior-atlas, collar and boundary-layer
    modules are not.

The runner (`build/probes/probe.py`) uses the same `lean` and `LEAN_PATH` and archives every run in
`build/probes/runs/`, taking the snapshot BEFORE the run.

| run | result | what it checked / changed |
|---|---|---|
| 001-TargetProbe | exit 0, 0 warnings | The Target, before the official freeze |
| 002-A | exit 0, 1 `sorry` + 3 unused-simp-arg warnings | Affine regularity, port law, equality clause; the symmetric side case was a deliberate `sorry` placeholder |
| 003-B | exit 0, 0 warnings | `not_false_true` + `side_unique` by cases (placeholder removed); unused simp args removed; `loopCircle` period test |
| 004-M | exit 0, 0 warnings | Endpoint laws `half_law`/`zero_one_law`, coverage, main theorem; std3 |
| 005-GateProbe | exit 0 | The generated gate (no receipt): ALL35 |

- The official proof body and imports are byte-identical to run 004-M. Only the module docstring was added.
- The official Target is byte-identical to run 001, and the official gate to run 005.
