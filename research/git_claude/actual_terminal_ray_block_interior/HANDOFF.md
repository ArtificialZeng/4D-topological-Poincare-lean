# HANDOFF — CL-ACTUAL-TERMINAL-RAY-BLOCK-INTERIOR

- Proof: `af868319e93524a4a62e4f5d6e5c0e9e4648e23d`. Frozen Target/Raw: `da3390f1bcd37c7ab57b069204e99bf197007d3f`.
- Commits: ACK `d2593de04`, report `b958e5900`.
- Author: Claude-Q. Status AUTHOR_VERIFIED, not independent semantic acceptance. No push.

## Consume

- Modules: `TerminalRayBlockInterior` (proof) and `TerminalRayBlockInteriorRaw`; the gate is
  `GateTerminalRayBlockInterior`.
- Objects: `research/git_claude/actual_terminal_ray_block_interior/objects/`.
- LEAN_PATH: prepend this objects directory to root `actual_terminal_shadow_smooth_pieces`'s LEAN_PATH. The verbatim
  copy is `environment/environment.json`, sha256 `fcbbc999f4bc763d2ca4ca0be2ef584c88a5fa29ea17b9afbd8db2c3ecff4369`.
- Namespace: `Poincare4D.ActualTerminalRayBlockInteriorProof`.

| theorem | statement |
|---|---|
| `terminalRayBlockInteriorTarget_holds` | the whole frozen target |
| `ray_not_mem` | `t < 1 →` original block ray `homotopyFun sign (symm t, coreCircle sign k z) ∉ FiniteKinkBoundary.boundarySet sign`; the contract's `0 < t < 1` is clause (1) |
| `ray_mem_iff` | boundary `↔ t = 1`, which is sharp |
| `local_mem_iff`, `outside_mem_iff` | root's `localRayPoint`/`outsideRayPoint` half representatives: boundary `↔ t = 1` |
| `local_radii`, `outside_normal`, `outside_base` | min local radius `= t*normalRadius`; outside normal `= t*normalRadius`; base `< outerRadius n` |
| `ray_chart` | `∃ i p, chartMap sign i p = …` for `t < 1`, via `exists_chartMap` |
| `stage_chart`, `shadow_chart` | SAME-Stage `actualRay (originalCircle …, t)` / every `shadow … r s` point (`r, s < 1`) `= stageBlock N v (chartMap c p)` |

## Receipts (current sources; every source and olean hash equals the live file)

| receipt | module | source sha256 | olean sha256 | exit |
|---|---|---|---|---|
| `build/TerminalRayBlockInteriorTarget-001.json` | `TerminalRayBlockInteriorTarget` | `6bb161a342b4866025122d9010def10eb3fd61ce580223958aa895e8f755756a` | `1c1895de249c55e21cdcc93a12db8800215a5d6bd37c51f67f555cefb129627c` | 0 |
| `build/TerminalRayBlockInteriorRaw-001.json` | `TerminalRayBlockInteriorRaw` | `2b362662c8b15d893d253a853055a4f87c38506ba1a2dc39b3cf46efa6e3d8b9` | `25182c5806b8de520d1395ba39bae0ae77903be74790d29e0f8c5be4ee005410` | 0 |
| `build/TerminalRayBlockInterior-001.json` | `TerminalRayBlockInterior` | `f355fe69f757f2e805b1fe08e548d89c739fb90350d8a9a0414f312a3587859b` | `9b53720c46d36666b06c610f79d6a1a293dfc3d7d8ebd44cdc87252e0758261d` | 0 |
| `build/GateTerminalRayBlockInterior-001.json` | `GateTerminalRayBlockInterior` | `0dd758c835123ffcad82a23d212c43c87bdc405c64f5e7290170e8744c9fc460` | `f8d42c2ece740bfb0e4b625a8fff1592f8eb01aafeef40ecad8c16f1edcbd3d3` | 0 |

All have zero warnings and std3.

**Gate-001:**
- ALL19 (private 0, generated 1), closure 82,533, std3/safety/`@exactRaw`;
- 17 USES;
- an EXACT whitelist of 141 sealed imports, all pinned in `SUPPLIER_PINS.json` with matching receipts;
- root `9d285a504`'s Stage retained-boundary law is NOT used; the block law is direct.

## Qualification

Review `d6d2a1063` §5 (L) is qualified:
- the Stage retained-boundary law exists (`9d285a504`), but the finite BLOCK law was missing; it is now proved;
- no counterexample exists; the corner-torus remark is withdrawn, since that torus is boundary only at the sharp
  endpoint `t = 1`.

## Remaining (not claimed)

- root's compact parameter / chart-refinement consumer (root owns it; not duplicated here);
- changed-`C_j` Casson arcs (blocked on the 4.2 reembedding);
- localization into one ball, and multi-chart composition;
- framing, Stage PS, Whitney/DET, 4.3–5.1.

The original theorem is OPEN.
