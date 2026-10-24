# Probe provenance

The runner is `build/probes/probe.py`: the same lean and LEAN_PATH as `environment/environment.json`, and a self-watchdog. Every run is archived under `build/probes/runs/`; no failed run was discarded.

| run | file | exit | note |
|---|---|---|---|
| 001 | Explore | 1 | printed `coefficient`/`homotopyAmbient`/`retractionAmbient`/`scaled`/`C`/`firstRadius`/`secondRadius`; two wrong namespaces |
| 002 | CornerTarget | 0 | frozen Stage 1, byte-identical |
| 003 | CornerFormula | 1 | stray `ring` in `localCoordinates_pos`; `field_simp` lacked `1-4r ≠ 0` |
| 004 | CornerFormula | 1 | wrong `ring` removed (in `radialLocalTime_pos` instead) |
| 005 | CornerFormula | 1 | `localCoordinates_pos` needs a final `ring`; redundant `rfl` |
| 006 | CornerFormula | 0 | std3; lint `<;>` → `;` |
| 007 | CornerFormula | 0 | clean, byte-identical to the official source |
| 008 | CornerStage2Target | 0 | frozen Stage 2, byte-identical |
| 009 | CornerStage2 | 1 | EqOn lambda scalars elaborated in ℕ; `convert` leftovers; endpoint membership |
| 010 | CornerStage2 | 1 | `rfl` cannot close ℕ-vs-ℝ scalars (diagnosed) |
| 011 | CornerStage2 | 1 | ℝ annotation fixed; `right_mem_Iic`/`left_mem_Ici` unknown |
| 012 | CornerStage2 | 0 | `mem_Iic.mpr le_rfl`; std3 |
| 013 | CornerStage2 | 0 | unused import removed; byte-identical to the official source |
