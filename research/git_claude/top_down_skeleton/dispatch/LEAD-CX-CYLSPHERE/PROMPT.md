# LEAD-CX-CYLSPHERE (lead: Claude, 2026-11-14): the boundary of the solid cylinder is a round 2-sphere

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox;
boundaries binding. Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_cylinder_sphere`. Everything else is read-only. No Git commands
  that change state, no installs, no environment edits, no sub-agents, no network.
- Lean only through `python3 environment/build.py <Module>` (official) and `python3 dev/probe/run.py dev/probe/X.lean` (probe; `dev/probe/Imp.lean`
  imports `R34Row3` and resolves `CylinderSphere`, run 001 exit 0). Caps 240 s / 8 GiB. PROBE first; strikes count official builds (three per
  module). Prefix `CylS`. HARD OUTPUT CAP 8 KB per tool output.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`, `Classical.choice`,
  `Quot.sound`. An unresolved step is a reason to TRY.

## Target (row 4 design helper A8; consumers: B4b via `GeometricDualMeridian`, whose sphere is `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`)
In namespace `Poincare4D.Thm51Rows34` (where `CylinderSphere := ↥cylinderSphere`, `cylinderSphere : Set (UnitDisk × unitInterval) :=
{p | ‖(p.1 : ℂ)‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1}`, `R34Row3.lean` l. ~145):
```
def cylinderSphereHomeomorph : CylinderSphere ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
theorem cylinderSphereHomeomorph_apply (p : CylinderSphere) :
    (cylinderSphereHomeomorph p : EuclideanSpace ℝ (Fin 3)) = ‖v p‖⁻¹ • v p   -- v as below
```

## Route (follow it)
1. `v p : EuclideanSpace ℝ (Fin 3) := !₂[(p.1.1 : ℂ).re, (p.1.1 : ℂ).im, (p.1.2 : ℝ) - 1/2]` (centre the cylinder at `(0, 1/2)`).
2. The gauge `N u := max (√(u 0 ^ 2 + u 1 ^ 2)) (2 * |u 2|)`: positively homogeneous (`N (r • u) = r * N u` for `r ≥ 0`), continuous, and
   `N u = 0 ↔ u = 0`.
3. Key fact: for `p` in `UnitDisk × unitInterval`, `p ∈ cylinderSphere ↔ N (v p) = 1` (since `‖z‖ ≤ 1` and `|t − 1/2| ≤ 1/2`, with equality in at
   least one exactly on the boundary). Hence `v p ≠ 0` on `CylinderSphere`.
4. Forward map `f p := ‖v p‖⁻¹ • v p` (continuous, lands in the unit sphere). Inverse `g u := the point with v = N u⁻¹ • u` (i.e. `z = (u 0 + i u 1)/N u`,
   `t = u 2 / N u + 1/2`; check `‖z‖ ≤ 1`, `0 ≤ t ≤ 1`, and membership by step 3 since `N (N u⁻¹ • u) = 1`).
5. `g (f p) = p`: `N (v p) = 1` and homogeneity give `N (f p)⁻¹ • f p = v p`. `f (g u) = u`: `‖u‖ = 1`.
6. Build the `Equiv` from `f`, `g`, then the homeomorphism either directly (continuity of `g` on the sphere, where `N u > 0`) or by
   `Continuous.homeoOfEquivCompactToT2` (`CylinderSphere` is compact: closed in the compact `UnitDisk × unitInterval`).
Modules ≤ 300 lines each (e.g. `CylSGauge`, `CylSMaps`, `CylSHomeo`), throwing audit `CylSAudit`, `REPORT.md`, `HANDOFF.md` after each module.
Final message (≤ 15 lines): status, official exit codes, `HANDOFF.md` path.
