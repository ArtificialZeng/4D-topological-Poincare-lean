# LEAD-CX-STAGE-BASE-A14, continuation (lead: Claude, 2026-11-13)

Your partial delivery is accepted by the lead's gate `AcceptStageBasePartial` (commit `b5bcb01f5` on `agent/codex-4`):
`a4_closed_geometry`, `a4_closed_coordinates`, `a4_child_topology`, the plumbing model lemmas, the frozen `SBaseStatements`.
The original brief still binds (same scope, boundaries, output cap, prefix `SBase`, three strikes per module).

New fact from the lead: the supplier you READ is importable here. `import Poincare4D.PlumbingRadialWindow` compiles in this scope's
environment and `Poincare4D.PlumbingCorner.radialWindow` resolves (lead probe `dev/probe/LeadRW.lean`, run 020, exit 0). Use it.

Do NOT stop at the first unresolved construction: an unresolved step is a reason to try the construction, not to end the run. Stop a
module only at its strike limit (three failed official builds or fifteen failed probes) and then continue with the next item.
1. A4 angular boundary chart (`SBaseChildChart.lean`): the chart with the explicit half-space target you wrote in `HANDOFF.md`
   (`u0 < delta`, `|u1 - tau0| < 1/4`, `0 < u2 < epsilon`, `|u3 - theta0| < pi`), inverse `childMap` at
   `q = (Complex.mk u1 u2, (delta - u0) * exp(i*u3))`, from `radialWindow` and `childMap_open`; source exactly the image of
   `childPiece ∩ phaseWindow`; inverse evaluates exactly as the frozen `childChart_apply`.
2. `GoodChart` and `Compat` with every A1 normal chart (`SBaseChildCompat.lean`), using the transition formulas you wrote (normal height
   `(normalRadius/delta) * u0`, base `(outerRadius - u2) * exp(2πi u1)`, normal angle `2π twist u1 + u3` with a locally constant integer
   branch); prove them, do not only state them.
3. A1 boundary charts (`SBaseBlockCharts*.lean`, one module per stratum: outside normal sheet, root outer face, convex rim, ports) as
   `OpenPartialHomeomorph`s with `GoodChart`, pairwise `Compat`, and literal boundary coverage.
4. Audit, `REPORT.md`, `HANDOFF.md` after every module.
Final message: status per item, official exit codes, `HANDOFF.md` path.
