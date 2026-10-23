# HANDOFF — CL-ACTUAL-TERMINAL-OPEN-TUBES

Status: **DONE (author-compiled).**
- ACK `d13a6d752`, freeze `bcc8b3232`, proof `0022c78f8`; this handoff commit follows.
- Gate-001: ALL25, std3, `@exactRaw`, zero warnings; root's live collar and boundary-layer modules are not imported.

## Consumer API (boundary tube input for root's positive-collar normal product)

Import `TerminalOpenTubes` from this scope's `objects/`. For the `LEAN_PATH`, see `environment/environment.json`: own
objects, then root's committed `083d11666` environment.

In `Poincare4D.ActualTerminalOpenTubesProof`:
- `openTube T N v k : C(loopCircle × ball 0 (radius (T.sign N v) k), PositiveBoundary T N)` and `openTube_val` (`rfl`);
- `isOpenEmbedding_openTube`, with `isEmbedding_openTube` and `isOpen_range_openTube`;
- `openTube_not_negative`;
- `openTube_zero`: the zero section is `terminalCircle`, by `rfl`;
- `ports_disjoint`;
- helpers:
  - `terminal_tube_not_other` and `terminal_tube_offSeam`: the whole closed terminal tube is off all other blocks;
  - `tube_mem_top`, `localTube` and `closedPoint`.

## Open

Root composes with `actual_positive_stage_collar`. Open: smooth/Kirby/framing, general position and Casson moves, 4.3,
CH, DET. No push. No models or agents.
