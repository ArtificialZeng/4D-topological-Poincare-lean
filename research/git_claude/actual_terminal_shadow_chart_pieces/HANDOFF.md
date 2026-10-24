# HANDOFF — CL-ACTUAL-TERMINAL-SHADOW-CHART-PIECES

- Proof: `92f1f4d70913a752346833d605c227d055e2921e`. Frozen Target/Raw: `c9b81ad08e3a739d5f8c820730c465f82c7dce3d`.
- Commits: ACK `ab08aa951`, report `c4db92cf3`.
- Author: Claude-Q. Status AUTHOR_VERIFIED, immediately usable; milestone semantic review later. No push.

## Consume

- Modules: `TerminalShadowChartPieces` (proof) and `TerminalShadowChartPiecesRaw`; the gate is
  `GateTerminalShadowChartPieces`.
- Objects: `research/git_claude/actual_terminal_shadow_chart_pieces/objects/`.
- LEAN_PATH: prepend this objects directory to root `actual_terminal_compact_chart_cover`'s LEAN_PATH. The verbatim
  copy is `environment/environment.json`.
- Namespace: `Poincare4D.ActualTerminalShadowChartPiecesProof`.

| theorem | statement |
|---|---|
| `terminalShadowChartPiecesTarget_holds` | the whole frozen target |
| `block_fin` | For original `n`, `sign`, `k` and `0<r<s<1`: `m`, `c : Fin m → ChartIndex n`, compact `D j ⊆ [0,1]²`, globally `ContDiff ℝ ∞` maps `b j` with `b j '' D j ⊆ sourceSet (c j)`, and literal half-circle `θ j` (continuous on `D j`); `⋃ θ j '' D j = univ`; `chartMap sign (c j) ⟨b j p,_⟩ = nativeBand sign k r s (θ j p)` for all `p ∈ D j` |
| clause (2) | the same, with `stageBlock T N N le_rfl i.1 (chartMap … ⟨b j p,_⟩) = shadow T N (originalCircle T N i) r s (θ j p)` |
| `block_pieces` | the same, finite-type indexed, with `θ j` equal to `thetaL` or `thetaO` |
| `reindex` | finite-type indexed data to `Fin m` |
| `clock_eq` | `clock r s (u,v) = (u, convexComb r s v)` on the square |

To feed root's p389 consumer `9fa54d4a3` (`finiteChartAvoidanceTarget`), set `b k := b j` and `J k := D j` for the
pieces in one chart `i`. Localization of intersections and the ARC side remain the consumer's inputs.

## Receipts (current sources; every source and olean hash equals the live file; zero warnings; std3)

| receipt | source sha256 | olean sha256 |
|---|---|---|
| `build/TerminalShadowChartPiecesTarget-001.json` | `8d166ba740215d98ffc70537aa190665e6d45742201f5fa52390610b7ab6c3a8` | `712a2df588b40073bcfcd4e94110a645f35889b07eabd1c596e5e4c4095c41f5` |
| `build/TerminalShadowChartPiecesRaw-001.json` | `e114bc89c483590a98715080f899ed08f32b10df7c7afe77e43203d7715444c1` | `a23302f3e6effa87ea0b666543753627a8d5ba41071bb7de4e3de38485312aac` |
| `build/TerminalShadowChartPieces-001.json` | `4cd968b35a6111e937091f6307433e781f84fc8ac1133c80d2e146798778f0cf` | `cd9f80218480757cab1d3d2e79a9a9dffe122e894f5bf540a50bf22445037e33` |
| `build/GateTerminalShadowChartPieces-001.json` | `e0a523eace1021ff8c6b13263d5c2003bfe064dfb318fff2bc918fea2d1d9817` | `619073dd9ef7b904fa7e7750d37881a4fef61886a8d8898d6a19faa29131e462` |

**Gate-001:** ALL25 (private 0, generated 5), closure 82,716, std3/safety/`@exactRaw`, 13 direct-supplier USES.

**Direct supplier pins** (`SUPPLIER_PINS.json`, efficiency clause; no transitive census). Each olean matches a
receipt, and each receipt's source matches both the commit blob and the live file:
- root `b8153fb6f` / `9e2630f50`: `TerminalCompactChartMain/Core/Target`, `InteriorPhysicalReadout`;
- root `7f21f0039` / `15a929967`: `TerminalShadowSmoothLocal/Geometry/Main`;
- my `af868319e` / `32655e229`: `TerminalRayBlockInterior`.

## Remaining (not claimed)

- native changed-`C_j` Casson ARCS (blocked on the 4.2 reembedding);
- localization into one ball, and multi-chart composition;
- framing, Stage PS, Whitney/DET, complete 4.3–5.1.

The original theorem is OPEN.
