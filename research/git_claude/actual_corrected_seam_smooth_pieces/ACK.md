# ACK — CL-ACTUAL-CORRECTED-SEAM-SMOOTH-PIECES

- Contract: integration `c924b14bd`, `coord/lead/tasks/CL-ACTUAL-CORRECTED-SEAM-SMOOTH-PIECES/TASK.md`.
- Owner: Claude-Q, same session, branch `agent/claude-q`. NEW exclusive scope
  `research/git_claude/actual_corrected_seam_smooth_pieces/`.
- Imports:
  - root's SEALED 18 pieces (`c76c08247`/`82a4e72fc`: `BoundarySmoothPiecesMain/Cells/Maps`);
  - my `CorrectedMarkSmoothLift` (`cd9fbf30d`) and `SeamCornerLocus` (`3576b7b30`).
- Root's `actual_boundary_piece_immersion` (differential rank) is neither duplicated nor imported.

## Spec defect found (reported BEFORE freezing; precise correction, nothing weakened)

The contract's outside piece uses `outsidePhysical negative (2*t-1, Re(scaled w), Im(scaled w))`. That has the
outside leg's ORIENTATION reversed.
- By `periodicFamily_second_half` (`3576b7b30`), circle phase `t ∈ [1/2,1]`, i.e. `z = (1+s)/2` with `s = 2t-1`,
  carries `outsideFamily (symm s) = outsidePoint (1-s) = outsidePoint (2-2t)`.
- **Counterexample:** `t = 1/2`, `w = 0`.
  - The actual `explicitAttachMap` point is `periodicFamily (1/2, 0) = localFamily (1, 0) = outsideFamily (1, 0)`
    (`faces_one`). Its finite outside base is `translation k (gamma 1 0)`, with real part `blockCenter k − 1`.
  - The literal formula gives base `translation k (gamma 0 0)`, with real part `blockCenter k + 1` (`gamma_zero`,
    `gamma_one`).
  - `FiniteKinkPlumbing.outsideInclusion` is injective, so NO outside representative can satisfy both the literal
    physical pair and the seam equality.
- **Correction:** `outsidePhysical negative (2 - 2*t, Re(scaled w), Im(scaled w))`, i.e. outside time `symm(2t-1)`.
  Everything else is kept.
- The literal version's failure is frozen as an explicit clause (`¬ …` at `(1/2, 0)`) and proved.

## Target (to freeze FIRST, full raw)

- `D = Icc 0 1 ×ˢ closedBall 0 normalRadius` in `ℝ × ℂ`.
- `a(p) = ((circleCoordinate (count k)).symm (p.1:loopCircle), w)`.
- The SAME `diskScale` is used: `scaled w = (radius parentSign k / normalRadius) • w`.
- Pieces, indexed by `Piece ⊕ Unit` (19):
  - local: `D ∩ {t ≤ 1/2} ∩ A⁻¹(cell (parentSign k) j)`, with `A(t,w) = (lineMap left right (2t), Re(scaled w),
    Im(scaled w))`;
  - outside: `D ∩ {1/2 ≤ t}`.
- Physical maps: `extension ∘ A`, and `(translation k (outsidePhysical (2-2t,…)).1, (…).2)`.
- Clauses, for all `n`, `parentSign`, `count`, `childSign`, `k`:
  - each piece closed, convex and smooth;
  - the cover equals `D`;
  - an actual local representative `r(p)` with `closedRealization r = F_j p` and
    `localInclusion ⟨k, r⟩ = explicitAttachMap a(p)`;
  - an actual outside representative `r_out(p)` with literal pair `F_out p` and
    `outsideInclusion r_out = explicitAttachMap a(p)`;
  - both followed by the `corrected_coherence` packaging;
  - the child value is `outsideInclusion (outerMark (markingTwist a))`, with pair `physical (childSign k) p`;
  - the literal-defect clause.

This is NOT Kirby zero framing, a full Stage PS atlas, general position, 4.3 or DET.
