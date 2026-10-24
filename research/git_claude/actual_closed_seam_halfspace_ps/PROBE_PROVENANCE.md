# Probe provenance — CL-ACTUAL-CLOSED-SEAM-HALFSPACE-PS

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`.

Official builds:
- Target-001 and Raw-001 (freeze `4dbfa4151`): exit 0, zero warnings.
- Proof `ClosedSeamHalfspace`-001: exit 0, zero warnings, std3.
- **Gate-001**: exit 0, zero warnings. It is the accepted gate.
  - ALL67 (private 0, generated 28), closure 31,356, std3, 33 USES, collaring-type names 0.
  - It requires my sealed `ClosedNormalSeam*` and root's sealed `OutsideSheetTarget`/`OutsideSheetRank` to be
    imported.
  - It enforces an EXACT whitelist of the 33 non-canonical sealed modules, every one pinned with a matching receipt.
  - It excludes root's concave scopes, root's sheet-cover consumers, my closed-port scope, and the interior atlas,
    collar and boundary layers.

The runner (`build/probes/probe.py`) uses the same `lean` and `LEAN_PATH` and archives every run in
`build/probes/runs/`, taking the snapshot BEFORE the run.

| run | result | what failed / changed |
|---|---|---|
| 001-TargetProbe | exit 0, 0 warnings | The frozen Target |
| 002-M | exit 1 | Parameter homeomorphism: wrong `change` pattern for band membership (`fun_prop` continuity fine) |
| 003-M | exit 1 | Whole proof: port-point membership elaborated before its type (`le_rfl` vs `0 ∈ Ici 0`); unused `n` binders |
| 004-M | exit 1 | `Set.left_mem_Ici` does not exist; `rw [← hp]` motive error (it hit `normalRadius` inside `Torus`) |
| 005-M | exit 0, 0 warnings | `mem_Ici.mpr le_rfl`; `hp` rewritten into `norm_mul_exp_arg_mul_I`; whole target, std3 |
| 006-Imp | exit 0 | Diagnostic: list the 35 non-canonical imports (33 suppliers + 2 own) |
| 007-GateProbe | exit 1 | Gate draft wrongly forbade root's sealed transitive chain (`CorrectedSeamSmoothPiecesTarget` etc.) |
| 008-GateProbe | exit 0 | The exact 33-module sealed whitelist: ALL67 |

- The official proof body is byte-identical to run 005-M. Only the module docstring was added.
- The official Target is byte-identical to run 001, and the official gate to run 008.
