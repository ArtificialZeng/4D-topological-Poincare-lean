# Handoff 09 — CL-WHITEHEAD-CANTOR-EXIT: actual Cantor exits for the original clasp disk

2026-10-19, Claude (Desktop, `agent/claude`). Packet `coord/dispatch/claude-whitehead-cantor-exit/` (integration
`dcc3f8a6`); ACK `5071ffbb`.

- Proof commit **`72bbe652`**.
- Source `research/git_claude/whitehead_cantor_exit/WhiteheadCantorExit.lean`, 267 lines, sha256
  `6eaa8a89…5039683b`.
- Object (on disk, git-ignored) `research/git_claude/whitehead_cantor_exit/objects/WhiteheadCantorExit.olean`.
- Imports exactly `CantorGapIntervals` (DS045 `bca4b268`) and `WhiteheadSpanningDiskBoxHeight` (`9fb2875a`); neither
  rebuilt.
- Built with the packet's `compile.py`: exit 0, empty output.
- All 22 theorems on `[propext, Classical.choice, Quot.sound]`; no `sorry`/`admit`/`axiom`.
- Receipt `whitehead_cantor_exit/RECEIPT.md`; evidence in `whitehead_cantor_exit/evidence/` and `audit/`.

## Proved (namespace `Poincare4D.BingShrinking.Whitehead.CantorExit`; root's definitions verbatim)

- `symmetricExitGoal_holds : SymmetricExitGoal` (`exists_symmetric_cantor_exits`). The exits are explicit,
  with `η = (1/3)^n / 4 / 3^(|v|+1)` and `n` chosen so that `(1/3)^n < ε`:
  - `leftEndpoint v - η = wordMap (v ++ false :: (replicate n true ++ [true])) (1/4)` (`leftExit_eq`);
  - `rightEndpoint v + η = wordMap (v ++ true :: replicate n false) (1/4)` (`rightExit_eq`).
- `quarterPoint_mem_cantorExitLevels u`: every `wordMap u (1/4)` lies in
  `cantorExitLevels = (cantorSet ∩ Ioo 0 1) \ ⋃ closedGap`.
  - In `cantorSet`: DS045 `wordMap_mem_cantorSet` and Mathlib `quarter_mem_cantorSet`.
  - In `Ioo 0 1`: `wordMap_eq` with the shift bounds.
  - In no closed gap. Not in an open gap because it lies in `cantorSet` (DS045 `notMem_cantorSet_of_mem_openGap`).
    Not an endpoint (`quarterPoint_ne`) by parity, using integral shifts: `(4 S_u + 1) 3^(b+1) = 4 · 3^a (3 S_w + c)`
    has an odd left side and an even right side.
- `originalBoxGoal_holds : OriginalBoxGoal` (`spanBox_gapCentre`): the box at the gap's centre and half-width is
  exactly `tube_R × closedGap v`.
- `exists_cantor_box_avoiding_disk : InstantiatedDiskGoal`, with `W = gapHalfWidth v + η`, so that
  `gapHalfWidth v < W < gapHalfWidth v + ε`.
  - Both `gapCentre v ∓ W` are exit levels.
  - Every listed property of the existing height and lift holds (`box_avoiding_height_contract`).
  - The strengthened identity `boxLift W L '' truncDisk R ∩ closedGapTube R = boxLift W L '' truncEdge R` holds, via
    the general `boxLift_image_inter_closedGapTube`. That lemma needs only `L ∓ W ∈ cantorExitLevels` and `L` in some
    closed gap, and is proved from `boxLift_image_inter_tube` and the hatch levels.
  - Open-box avoidance holds.

## Notes

1. No substitution of the printed `±½((1/3)^(k+1) + r')` (handoff 07, note 2b): the two memberships are proved
   directly for the chosen `W`. The proved amplitude is `|θ| ≤ W < gapHalfWidth v + ε`, as the packet requires.
2. The same instantiated disk is a flat 2-cell by `isFlatTwoCell_boxLift` (`0cc63da3`,
   `WhiteheadSpanningDiskFlat.lean`), with `W > 0`. It is not imported here, to keep the packet's import list exact.
3. Proposed next finite input for the sub-induction (p. 408, "nearby new values … since the Cantor set is a perfect
   set"), in the same scope unless root prefers otherwise: quarter points are dense in the exit levels. For every
   `x ∈ cantorSet` and `δ > 0` there are infinitely many distinct quarter points within `δ` of `x`, from
   `cell`-shrinking (DS045 `cell`, `wordMap_eq`). This gives the distinct nearby `C.S.⁻` values `v_{k+1}^j`.

## Not claimed

`closedGapTube R` is not identified with the actual descendant/ramified boxes. Also not claimed: sub-induction,
uniform limit, multi-disk disjointness, limiting flatness, §8 Type-II pair, DET, the original theorem.
