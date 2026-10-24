# HANDOFF: CL-RESUME-C3-SMOOTH-CREASE

Claude-Q, branch `agent/claude-q`, scope `research/git_claude/actual_c3_smooth_crease/`. Not pushed.

## Commits

- ACK: `f8403be2f`.
- Freeze: `af16c3e21`.
- Proof: the commit before this handoff.

## For root

- **LEAN_PATH.** Prepend `research/git_claude/actual_c3_smooth_crease/objects` to root's committed `actual_c3_negative_native_readout` LEAN_PATH; this is exactly `environment/environment.json`.
- **Imports and names.** `import SmoothCrease`, then use `Poincare4D.ActualC3SmoothCrease`:
  - `smoothCreaseFullTarget_holds`: the frozen type.
  - `smoothCrease_contDiff`, `smoothCrease_left`, `smoothCrease_right`, `smoothCrease_eq_max`, `abs_smoothCrease_le`, `abs_sub_smoothCrease_le`: the crease.
  - `creaseMap_max`, `creaseMap_smooth_eq`, `creaseMap_contDiff`, `creaseMap_congr`: the map.

## Receipts

All receipts: Lean 4.35, zero warnings.

| receipt | exit | source |
|---|---|---|
| SmoothCreaseTarget-001 | 0 | 0f4afcea7208 |
| SmoothCrease-001 | 0 | f0f7cc51a3b9 |
| AuditSmoothCrease-002 (ALL28, std3, safety, SUPPLIED ×2) | 0 | 22b3fc32d4aa |

The failed `AuditSmoothCrease-001` (an rfl lemma in the required list) is preserved.

## Boundary

- This is a local smooth candidate, equal to the original map outside `|r - 1/8| < ε`.
- Not proved: time ends, seams or global C3, ambient isotopy, a full immersion (root owns the derivative injectivity and the port containment), Whitney/DET, and the original theorem.
- The global seam remains unproved.
