# HANDOFF — CL-ACTUAL-TERMINAL-ATTACHING-CIRCLES

Status:
- **Part 1 PROVED.**
- **Part 2: the plain zero-time injectivity is FALSE for negative-sign ports, with an exact collision PROVED.**
  Positive-sign ports are OPEN.

Commits: ACK `7c07cc7f6`; freeze/proof `16d017325`/`b543a9ca8` and `3ed454508`/`04813b84e`; this handoff follows.
Gates ALL16 and ALL22, std3, `@exactRaw`, zero warnings.

## Consumer API

For the `LEAN_PATH`, see `environment/environment.json`: own objects, then root's committed `4634b3ec0` environment.

`Poincare4D.ActualTerminalAttachingCirclesProof` (module `TerminalAttachingCircles`):
- `terminalCircle T N v k : C(loopCircle, PositiveBoundary T N)` and `terminalCircle_val` (`rfl`);
- `isClosedEmbedding_terminalCircle`;
- `terminalCircle_not_negative`;
- `ports_disjoint` and `vertices_disjoint`;
- `tube_ne_rootMark`: ANY block's original tube point avoids the root's corrected marking;
- `localCircle`.

`Poincare4D.ActualTerminalZeroTimeProof` (module `TerminalZeroTime`):
- `terminalZeroTimeCollisionTarget_holds`;
- `projection_val`: zero-time value at the top;
- `block_collision`: block level, for `sign k = true`;
- `middle_retraction_zero` and `local_collision`.

## For root's annular-shadow specification

The literal circle of a NEGATIVE-kink terminal port has a non-injective zero-time end (`1/8 ↦ 1/4`). This comes from
the middle-phase corner-torus arc and the original axes retraction. A full embedded annulus to the spine therefore
needs a specification change; root decides which. Positive-sign ports are OPEN; the leaves are listed in `REPORT.md`.

No push. No models or agents.
