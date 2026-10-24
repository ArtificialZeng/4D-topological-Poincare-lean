# HANDOFF: CL-RESUME-C3-NEGATIVE-CORNER

Claude-Q, branch `agent/claude-q`, scope `research/git_claude/actual_c3_negative_corner_formula/`. Not pushed.

## Commits

- ACK: `66e1292e0`.
- First target: freeze `e341f3d8c`, proof `2b52ee439`.
- Main target: freeze `cb520a6ce`, proof = the commit before this handoff.

## For root

- **LEAN_PATH.** Prepend `research/git_claude/actual_c3_negative_corner_formula/objects` to the `actual_c3_corner_formula` LEAN_PATH; this is exactly `environment/environment.json`.
- **Imports and names.** `import NegativeCorner`, then use `Poincare4D.ActualC3NegativeCornerFormula`:
  - `negativeLocalTarget_holds` and `negative_local_formula`: the ORIGINAL negative local coordinates, both sides.
  - `negativeCornerTarget_holds`: the SAME `thirdCoreTrack` (sign `true`) with the actual two-branch ambient readout.
  - `left_track`, `right_track`, `negStart`, `original_attach_neg`: the pieces.

## Receipts

All receipts: Lean 4.35, zero warnings; gate `AuditNegativeCorner-001` ALL47, std3, safety, SUPPLIED ×4.

## Semantic red line (respected)

- The left branch has equal radii and a moving angle, the right branch a fixed angle and a moving radius.
- The positive radius homeomorphism is not claimed to apply. There is no no-go and no global-smoothing claim.

## Still OPEN

- The negative native chart readout and the image smoothing.
- The global atlas and seams.
- Whitney disks and DET.
- The full original theorem.
