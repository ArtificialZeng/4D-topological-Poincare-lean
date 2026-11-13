# LEAD-CX-CYLSPHERE final handoff

Status: AUTHOR_VERIFIED; helper A8 complete; ready for Claude review/integration.
No blocker and no residual mathematical premise.

Import `CylSHomeo` from this task's `objects/` (or integrate its three source
modules in dependency order: `CylSGauge`, `CylSMaps`, `CylSHomeo`). The supplied
supplier environment resolves all existing imports without a dependency rebuild.

Exports in `Poincare4D.Thm51Rows34`:

- `cylinderSphereHomeomorph : CylinderSphere ≃ₜ
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`.
- `cylinderSphereHomeomorph_apply`: its underlying vector is
  `‖CylSv p‖⁻¹ • CylSv p`.
- `CylSv p`: the exact requested centred vector `(re z, im z, t-1/2)`.

Official exits: `CylSGauge-001 = 0`, `CylSMaps-001 = 0`,
`CylSHomeo-001 = 0`, `CylSAudit-001 = 0`. No official failures.
All source files are below 300 lines. Final hashes are in `MANIFEST.json`.
The throwing audit passed for both target roots and all 56 owned proof
constants, with only `propext`, `Classical.choice`, `Quot.sound` transitively.
Details, exact interfaces and receipt paths are in `REPORT.md`.

This is the cylinder-boundary helper for row 4/B4b; it does not establish the
full Freedman/Poincare theorem. Independent leader review and consumer
integration remain outside this task's write scope. No Git state was changed.
