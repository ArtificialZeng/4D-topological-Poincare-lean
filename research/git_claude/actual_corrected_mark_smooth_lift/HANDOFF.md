# HANDOFF — CL-ACTUAL-CORRECTED-MARK-SMOOTH-LIFT

Status: **DONE (author-compiled).**
- ACK `39b0ed007`, freeze `ab6fc59f6`, proof `cd9fbf30d`; this handoff commit follows.
- Accepted gate: Gate-002, ALL14, std3, `@exactRaw`, zero warnings. Gate-001's ineffective root-module substring is
  documented and kept.

## Consumer API (module `CorrectedMarkSmoothLift`, namespace `Poincare4D.ActualCorrectedMarkSmoothLiftProof`)

- Frozen: `ActualCorrectedMarkSmoothLiftNext.lift m` and `ActualCorrectedMarkSmoothLiftNext.physical sign`.
- `correctedMarkSmoothLiftTarget_holds`.
- `contDiff_lift m`, `contDiff_physical sign`, `lift_neg_lift`, `lift_lift_neg`.
- `contDiff_circleExp`: smooth real phase ↦ `(Circle.exp θ : ℂ)` is smooth.
- `twist_base` and `twist_normal`: the literal `markingTwist` in the real phase.

For the `LEAN_PATH`, see `environment/environment.json` (the official435 path).

## For root

This child map composes with your parent pieces (`940a302f3`) in the Stage-seam PS assembly.

Not done: the Stage PS assembly and corner rounding, Kirby K1–K4, Whitney/DET, Casson, 4.3. No push. No models or
agents.
