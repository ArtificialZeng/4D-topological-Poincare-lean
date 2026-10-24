# HANDOFF: CL-RESUME-C3-NEGATIVE-PIECE-COVER

Claude-Q, branch `agent/claude-q`, scope `research/git_claude/actual_c3_negative_piece_cover/`. Not pushed. Commit author: `Claude proof engineer <claude@local.invalid>`.

## Commits

- ACK: `39d22c594`.
- Freeze (Target001): `d98bf8c75`.
- Proof: `de694c27b`.

## For root

- **LEAN_PATH.** Prepend `research/git_claude/actual_c3_negative_piece_cover/objects` to the committed `actual_c3_terminal_negative_boundary` LEAN_PATH. This is exactly `environment/environment.json`.
- **Imports and names.** `import C3NegPieceCover`, then use `Poincare4D.ActualC3NegativePieceCover`:
  - `negativePieceCoverTarget_holds`: the frozen type.
  - Pieces: `pieceLeft T w hk`, `pieceRight T w hk : ℂ → ieSet T (parent w)`, and `pieceLeft_contMDiff`, `pieceRight_contMDiff` (global `ContMDiff IPlane JFour ∞`).
  - On `K`: `pieceLeft_on_rect`, `pieceRight_on_rect` (the SAME `lChartDiffeo … (readoutIndex T w hk)` plus `readoutShift`).
  - Labels and cover: `left_label`, `right_label`, `window_cover`; `pieceRect`, `pieceRect_isCompact`.
  - Readout on the whole interval: `window_readout`, `window_reads_track` (every `t : I`, `0 < r < 1/4`).
  - Branch identities: `physical_eq_left`, `physical_eq_right`.
  - Chart-source buffer: `left_mem`, `right_mem`.
  - Clamps: `clamp`, `clampT`, `clampR`, `clampPt` with `_contDiff`, `_eq`, `_mem`.
- **Consumer shape.** For `compactCrossDiskFamilyPreparationTarget_holds` with `X = ieSet T (parent w)`, `κ = Bool`, `e = (pieceLeft, pieceRight)`, `K = fun _ => pieceRect`, the `T2Space` and `IsManifold` instances resolve (diagnostic run `004`). The consumer's other inputs are root's.

## Receipts

All receipts: Lean 4.35, zero warnings. The olean hashes equal the committed `objects/`.

| receipt | exit | source |
|---|---|---|
| C3NegPieceCoverTarget-001 (frozen) | 0 | f63f9de9e684 |
| C3NegPieceCover-001 | 0 | fd698f939b7a |
| AuditC3NegPieceCover-001 (ALL77, std3, safety, 15 USES, forbidden old readouts unused, SUPPLIED ×2) | 0 | 77e4728f79b5 |

## Notes

- **Constants.** The contract's buffer `t ∈ (3/64, 17/64)`, `|r - 1/8| < 1/192` is CORRECT, but only by a joint bound in `(t, r)`; separate extremes fail. The joint bound is proved in `right_mem`.
- **Disclosure.** `chart_reads_track` appears in the closure only through the base-point witness in root's DEFINITION of `readoutIndex`.

## Boundary

- This covers ONE corner window (negative corner, `t ∈ [1/16, 1/4]`, `r ∈ [31/256, 33/256]`) of the ORIGINAL baseline map.
- Remaining explicit obligations: the other angular pieces and child disks, cap general position, and applying the consumer.
- Not claimed: global C3 smoothness, finiteness of source pairs, genericity, Whitney/DET, the theorem. The original theorem remains OPEN.
