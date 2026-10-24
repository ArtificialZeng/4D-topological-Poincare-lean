# HANDOFF: CL-RESUME-CHILD-COMPACT-PIECE-COVER

Claude-Q, branch `agent/claude-q`, scope `research/git_claude/actual_child_compact_piece_cover/`. Not pushed. Commit author: `Claude proof engineer <claude@local.invalid>`.

## Commits

- ACK: `16fa75532`.
- Freeze: `c05631f29`.
- Proof: `576796998`.

## For root and Codex-3

- **LEAN_PATH.** Prepend `research/git_claude/actual_child_compact_piece_cover/objects` to the committed `actual_child_core_native_germs` LEAN_PATH. This is exactly `environment/environment.json`.
- **Imports and names.** `import ChildPieceCover`, then use `Poincare4D.ActualChildCompactPieceCover`:
  - `childCompactPieceCoverTarget_holds : childCompactPieceCoverTarget`, the contract's finite form: for every compact `K ⊆ ball 0 (outerRadius (kinkCount 2 w))` there are `n`, `e : Fin n → ℂ → ieSet T (parent w)` and `L : Fin n → Set ℂ`, the `e i` global `ContMDiff IPlane JFour ∞` and the `L i` compact, covering every ORIGINAL core value over `K`.
  - `childLocalPieceTarget_holds : childLocalPieceTarget`: at every interior `x`, `δ > 0`, the chart `i` and a global smooth `e`, equal to `lChartDiffeo … (childChartIndex T w i) (y, 0)` AND to the literal `truncC3Map T w (Sum.inl y)` on `closedBall x δ ⊆ ball 0 R`.
  - `childPieceCoverTarget_holds`: both together. Also `local_piece` and `compact_cover`.
- **Use in `collaredFiniteHitsTarget`.** Take `κ = Fin n` and `K i = L i`. The child-core part of `range F` then lies in `⋃ i, e i '' L i`. The other parts of `range F` (child boundary/time-zero seam, cylinder angular patches) need their own pieces.

## Receipts

All receipts: Lean 4.35, zero warnings. The olean hashes equal the committed `objects/`.

| receipt | exit | source |
|---|---|---|
| ChildPieceCoverTarget-001 (frozen) | 0 | 0889744ef0a8 |
| ChildPieceCover-002 (001 superseded, same proofs) | 0 | 2e07d591051e |
| AuditChildPieceCover-001 (ALL14, std3, safety, 14 USES, CONSUMES compact_cover → local_piece, SUPPLIED ×4) | 0 | c7b4695b31c6 |

## Boundary

- Only compact sets in the OPEN child disk are covered. The child boundary circle, the time-zero seam and the cylinder angular patches remain root obligations.
- Not claimed: a full C3 cover, Whitney/DET, the theorem. The original theorem remains OPEN.
