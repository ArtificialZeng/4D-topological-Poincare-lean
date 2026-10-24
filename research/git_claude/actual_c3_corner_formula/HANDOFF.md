# HANDOFF: CL-ACTUAL-C3-CORNER-FORMULA (FINAL round before the user-directed project pause)

Claude-Q, branch `agent/claude-q`, scope `research/git_claude/actual_c3_corner_formula/`. Not pushed.

## Pause boundary (user decision)

- The user has PAUSED the whole project after the current round (integration `c45639cc7`, `coord/STOP_AFTER_CURRENT.json`; automatic patrol PAUSED).
- This handoff closes Claude-Q's last task. No successor was taken, no new proof was extended, and no agent was started. All WIP and failure logs are preserved. The project waits for a future model.

## Commits

- ACK `f57b85ab7`.
- Stage 1: freeze `4d30e5cf3`, proof `7dddb35fb`.
- Stage 2: freeze `1d7e8c31c`, proof = the commit before this handoff.

## Results

All results: Lean 4.35, zero warnings; gate ALL69, std3. `import CornerStage2`, namespace `Poincare4D.ActualC3CornerFormula`.

- **`cornerFormulaTarget_holds`.** The exact positive-sign formula of the ORIGINAL track at the ORIGINAL `radialSource` on all of `0 < r < 1/4`, both sides of `r = 1/8` included.
- **`physicalCornerTarget_holds`.** At `t = 1/8` the physical curve has one-sided velocities `(-(9/8) a₁, 0)` and `(0, (9/8) a₂)`. They are independent, so the curve is not differentiable at `r = 1/8`. It is linked to the original track.
- **`nativeCornerTarget_holds`.** The SAME `ieFamily` chart (the parent left-port disk chart) reads the original map as `physicalCurve + c` near `r = 1/8`, so the original map is not `MDifferentiableAt` there.

## Honest scope

- **No obstruction to smoothness is claimed.** Non-differentiability of the physical/original PARAMETRIZATION does NOT imply that no smooth reparametrization, immersion or rounding exists. A literal-model corner is not a Freedman defect.
- **Unstarted successor idea (NOT proved, NOT started).** Re-coordinatize the source by `t = 1 - 8 min(a, b)`, `r = 1/8 + (b - a)/(2 - 8 min(a, b))`, where `(a, b)` are the physical radii. This inverts `cornerRadii` on its image and may present the image as a plane piece.
- **Not covered.** The negative sign, global seam or cylinder smoothness, Whitney disks and DET are OPEN.
- The full original theorem remains OPEN.
