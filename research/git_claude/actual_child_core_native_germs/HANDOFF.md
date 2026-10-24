# HANDOFF: CL-ACTUAL-CHILD-CORE-NATIVE-GERMS

Claude-Q, branch `agent/claude-q`, scope `research/git_claude/actual_child_core_native_germs/`. Not pushed.

## Commits

- ACK: `b8cb67cde`.
- Freeze: `4e8debe71`.
- Proof: `2c2d671b8`.

## For consumers

- **LEAN_PATH.** Prepend `research/git_claude/actual_child_core_native_germs/objects` to the `actual_c3_full_track_control` LEAN_PATH; this is exactly `environment/environment.json`.
- **Imports and names.** `import ChildCoreGerm`, then use `Poincare4D.ActualChildCoreNativeGerms`:
  - `childCoreNativeGermTarget_holds`: the frozen raw type. At every `‖x‖ < outerRadius m` there is a germ `g` that is `ContMDiffAt IPlane JFour ∞`, has injective `mfderiv`, and eventually equals the literal `truncC3Map T w (Sum.inl y)`.
  - `childChartIndex T w i` and `childChart_val`: the child CP3 chart `i` as an `ieFamily` member, and its literal value.
  - `core_blockChart`, `exists_blockSrc`, `norm_lt_of_blockSrc`: block-level, for every finite signed kink count.

## Receipts

All receipts: Lean 4.35, zero warnings.

| receipt | exit | source |
|---|---|---|
| ChildCoreGermTarget-001 | 0 | f902eb4138eb |
| ChildCoreBlock-001 | 0 | 4ec48c163667 |
| ChildCoreGerm-001 | 0 | 590491716ffd |
| AuditChildCoreGerm-001 (ALL20, std3, safety, SUPPLIED ×2, 16 USES) | 0 | 87ef7ffa3a5f |

## Frozen-statement adjustments (notation only)

- `Metric.mem_closedBall_zero_iff` → `mem_closedBall_zero_iff` (the former does not exist).
- `hT` → `_hT` (unused binder).

There is no substantive specification defect.

## Still OPEN

- The boundary circle and the disk–track seam regularity.
- The cylinder regularity, and root's source gluing and descent.
- A global immersion; transversality and genericity against other pieces.
- Framing, Whitney disks and DET.
- The full original theorem.
