# Freeze — CL-ACTUAL-CORRECTED-SEAM-SMOOTH-PIECES

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3 axioms. Hashes are in
`TARGET_FREEZE.json`; the generator is `spec/gen_target.py`.

Definitions, the contract's formulas:
- `D = Icc 0 1 ×ˢ closedBall 0 normalRadius`;
- `scaled w = (radius parentSign k / normalRadius) • w`, the SAME `diskScale`;
- `firstHalf p = (lineMap left right (2t), Re(scaled w), Im(scaled w))`;
- `piece (.inl j) = D ∩ {t ≤ 1/2} ∩ firstHalf⁻¹(cell j)`, and `piece (.inr ()) = D ∩ {1/2 ≤ t}`;
- `physicalMap (.inl j) = extension j ∘ firstHalf`, and `physicalMap (.inr ()) = outsideF`, the translated
  `outsidePhysical (2 - 2t, …)`;
- `seamPoint p = ((circleCoordinate (count k)).symm t, w)`.

`correctedSeamSmoothPiecesTarget` holds for every `n`, `parentSign`, `count`, `childSign`, `k`. It has six clauses:
1. pieces are closed and convex, with `ContDiff ℝ ∞` physical maps;
2. their union is exactly `D`;
3. local pieces have an actual `LocalPatch` representative `r`: `closedRealization r = F_j p`,
   `localInclusion ⟨k, r⟩ = explicitAttachMap (seamPoint p)`, and the `childrenInclusion`/`parentInclusion` seam
   equality holds;
4. the outside piece has an actual `Outside n` representative `r`: its pair is `F_out p`,
   `outsideInclusion r = explicitAttachMap (seamPoint p)`, and the seam equality holds;
5. on the child side, `correctedMark = outsideInclusion (outerMark (markingTwist ·))`, whose pair is
   `physical (childSign k) p`;
6. the literal `2t - 1` outside formula FAILS (a `¬` clause).

**Spec correction** (reported in ACK `fef929640` before freezing). The outside time is `2 - 2t = symm(2t-1)`, not the
literal `2t - 1`. Counterexample at `(1/2, 0)`: the actual base is `translation k (gamma 1 0)`, the literal one
`translation k (gamma 0 0)`, and their real parts differ by 2. Nothing is weakened.

No new premise. The raw consumer is `exactRaw`.
