# HANDOFF: CL-RESUME-C3-NEGATIVE-SOURCE

Claude-Q, branch `agent/claude-q`, scope `research/git_claude/actual_c3_negative_source_chart/`. Not pushed.

## Commits

- ACK: `4075540d7`.
- Freeze: `dd94b9252`.
- Proof: the commit before this handoff.

## For root

- **LEAN_PATH.** Prepend `research/git_claude/actual_c3_negative_source_chart/objects` and `actual_c3_negative_corner_formula/objects` to root's committed `actual_c3_corner_source_chart` LEAN_PATH; this is exactly `environment/environment.json`.
- **Imports and names.** `import NegativeSource`, then use `Poincare4D.ActualC3NegativeSourceChart`:
  - `negativeSourceChartTarget_holds`: the frozen type.
  - `negCornerChart`, `negCornerChart_source`, `negCornerChart_form`, `neg_singleton_fibers`: the Sum-level chart and its fibers.
  - `radialInclNeg_openEmbedding`, `halfTime_negative_mem`: the sign-`true` circle factor.

## Receipts

All receipts: Lean 4.35, zero warnings.

| receipt | exit | source |
|---|---|---|
| NegativeSourceTarget-001 | 0 | 53a71205e511 |
| NegativeSource-001 | 0 | 243439dc66ae |
| AuditNegativeSource-001 (ALL22, std3, safety, SUPPLIED ×2) | 0 | 983817680da1 |

## Boundary

- Source chart only; the negative original image is NOT claimed smooth or immersed.
- Not claimed: a global source atlas, seams, ambient isotopy, Whitney/DET, the theorem.
