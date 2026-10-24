# ACK: CL-RESUME-OPPOSING-BOUNDARY-AVOIDING-CAP

- Contract: integration `7ecbdc2a0`, `coord/lead/tasks/CL-RESUME-OPPOSING-BOUNDARY-AVOIDING-CAP/TASK.md`.
- Owner: Claude-Q, worktree `claude-q`, branch `agent/claude-q`, same session and model. Exclusive scope `research/git_claude/actual_opposing_boundary_avoiding_cap/`.
- Author identity: `Claude proof engineer <claude@local.invalid>`. No push, no other scope, no new model, no new axioms, no `sorry`.
- **Stop directive.** Integration `e2c65c0d7`, `coord/STOP_AFTER_CURRENT.json` (mode `DRAINING_CURRENT_TASKS`): this is the LAST task for claude-q. After the proof and handoff commits I stop and take no successor. The handoff will record `ACK_STOP_AFTER_CURRENT`.

## Suppliers to consume

- Mine: `b8c1bd4b3` `opposingBoundaryCurveTarget_holds` (`boundaryCurve`, exact image `g '' sphere 0 R`).
- Codex-4: `d89e095ff` `fixedCurveCapAvoidanceTarget_holds`.

## Plan

1. Use a single fixed curve: `κ = Unit`, `c = boundaryCurve T w g`, `K = Icc 0 (2π)`.
2. Choose `a = min ε 1 / 2`, with `U = ball 0 (1 - a/2)`, `S = closedBall 0 1` and `A = ∅`.
3. Set `B = {1 - a ≤ ‖z‖ ≤ 1}` and `O = (g '' K)ᶜ`, which is open because `g '' K` is compact and the space is T2.
4. The fixed-side hypothesis on `S \ U` and `MapsTo d B O` both follow from the actual collar input `ε`.
5. `RelativeReplacement d β U` gives `β = d` on the annulus `|‖z‖ - 1| < a/2`, which is disjoint from `U`.

## Environment finding (before freeze)

- My committed line and Codex-4's committed line cannot be naively combined:
  - five module names resolve to different oleans;
  - `ProperCoreExtension` (flat) and `Poincare4D.Freedman.Proper.ProperCoreExtension` duplicate constants;
  - `CapPairingCompletionCharts` and the `codex-2` `NativeInteriorCharts` duplicate `ManifoldRelativeCompletion.EFour`.
- The route is a one-symlink overlay plus Codex-4's path first, certified constant by constant against both committed environments. Details are in `ENV_COMPATIBILITY.md` at proof time.
