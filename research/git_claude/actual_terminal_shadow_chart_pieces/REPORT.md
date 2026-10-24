# REPORT — CL-ACTUAL-TERMINAL-SHADOW-CHART-PIECES

- Contract: integration `322cda278`.
- Author: Claude-Q (`agent/claude-q`), exclusive scope `research/git_claude/actual_terminal_shadow_chart_pieces/`.
- Commits: ACK `ab08aa951`, freeze `c9b81ad08`, proof `92f1f4d70`.
- Status: AUTHOR_VERIFIED, immediately usable. Not independent semantic acceptance.

## Result

`Poincare4D.ActualTerminalShadowChartPiecesProof.terminalShadowChartPiecesTarget_holds :
terminalShadowChartPiecesTarget` (`source/TerminalShadowChartPieces.lean:261`) is compiled against the FROZEN
`exactRaw`.

**(1) The original finite block.** `block_fin` (`:250`). For every `n`, `sign`, `k` and `0 < r < s < 1` there exist
`m`, `c : Fin m → ChartIndex n`, compact `D j ⊆ [0,1]²`, GLOBALLY `ContDiff ℝ ∞` maps `b j : ℝ×ℝ → Ambient` with
`b j '' D j ⊆ sourceSet (c j)`, and `θ j`, continuous on `D j`, such that:
- each `θ j` is literally `(↑(u/2), projIcc v)` (local half) or `(↑((1+u)/2), projIcc v)` (outside half);
- `⋃ j, θ j '' D j = univ`, the WHOLE `loopCircle × I`. This includes both time ends `v = 0, 1` (original times
  `r`, `s`) and both seam halves (`u = 0, 1`);
- for ALL `p ∈ D j`: `chartMap sign (c j) ⟨b j p, _⟩ = nativeBand sign k r s (θ j p)`.

**(2) The SAME Stage.** Clause (2) of `terminalShadowChartPiecesTarget_holds`. The same data with
`stageBlock T N N le_rfl i.1 (chartMap (T.sign N i.1) (c j) ⟨b j p, _⟩) = shadow T N (originalCircle T N i) r s (θ j p)`.

There is no chart, differentiability, cover or success input, and no replacement annulus.

## Construction (`block_pieces` `:104`)

1. **Affine original clock.** `clock r s (u,v) = (u, (1−v)r + vs)` (`:44`). On the square it is literally
   `(u, convexComb r s v)` (`clock_eq` `:59`).
2. **Local half.** For each of root's 18 original local smooth pieces `DP j` (`7f21f0039` `localPieces`) and each
   canonical chart `i`, take `K = (square ∩ clock⁻¹ DP j) ∩ thetaL⁻¹ (Dc i)`.
   - `Dc` is root's native compact chart cover (`b8153fb6f` `terminalCompactChartTarget_holds`).
   - `K` is compact.
   - The chart readout on `K` is `bc i ∘ thetaL`.
   - The physical readout is `FP j ∘ clock`, which is smooth.
   - `PhysicalReadout` holds via root's exact `original_halves` (`band_local` `:69`) and `localPieces`' agreement.
   - Root's `compact_readout_pieces` refines `K` into compact sets with globally smooth affine readouts equal to the
     chart readout.
3. **Outside half.** The same with `K = square ∩ thetaO⁻¹ (Dc i)` and the globally smooth
   `outsideExtension ∘ clock` (`band_outside` `:75`, `outsideExtension_agrees`).
4. **Index and coverage.**
   - The index type is `(Piece × ChartIndex × ReadoutIndex) ⊕ (ChartIndex × ReadoutIndex)`. It is finite, using
     root's `finite_chartIndex` and `interiorPhysicalReadoutTarget_holds.1`, and is reindexed by `Fin m`
     (`reindex` `:82`).
   - Coverage uses my `loop_halves` (`af868319e`): every `z` is `u/2` or `(1+u)/2`. With `clock_mem`, the local
     pieces' cover of the square and the chart cover's `univ`, every `(z, w)` is hit at `(u, w)`.
5. **Stage.** Root's `original_stage_ray` (as in root's `original_shadow_compact_chart_cover`).

There is no mathematical obstruction: every glue is a literal formula or a supplied theorem.

## Evidence

- **Official 4.35 builds** (environment `88f0f565…`: root `b8153fb6f`'s LEAN_PATH verbatim, own objects prepended).
  All exit 0, zero warnings:

  | build | source sha256 | olean sha256 |
  |---|---|---|
  | Target-001 | `8d166ba7…` | `712a2df5…` |
  | Raw-001 | `e114bc89…` | `a23302f3…` |
  | Proof-001 | `4cd968b3…` | `cd9f8021…` |
  | Gate-001 | `e0a523ea…` | `619073dd…` |

  Every source and olean hash equals the live file.
- **Gate-001**, derived from my `af868319e` gate:
  - ALL25 owned declarations (private 0, generated 5: `_proof_k` and `eq_1` auxiliaries);
  - every owned declaration std3, with no owned axiom, unsafe, partial or implementedBy declaration;
  - transitive closure 82,716, no unsafe constant;
  - `@exactRaw`;
  - all 13 direct-supplier names USED;
  - collaring-type names: 168, all via canonical `nodeBlock`.
- **Efficiency clause.** There is no import whitelist, no 141-module census and no rebuild.
  - `SUPPLIER_PINS.json` pins only the 8 direct supplier modules: root `b8153fb6f` (`TerminalCompactChartMain`, `Core`,
    `Target`, `InteriorPhysicalReadout`); root `7f21f0039` (`TerminalShadowSmoothLocal`, `Geometry`, `Main`); my
    `af868319e` (`TerminalRayBlockInterior`).
  - For each, the resolved olean equals a supplier receipt's `olean_sha256`, and that receipt's source equals the blob
    at the supplier commit and the live file.
- **Probes.** `PROBE_PROVENANCE.md`; runs 001–006, all retained. Two runs failed, with ordinary errors fixed.

## Not claimed

- the native changed-`C_j` ARC constructor (blocked on the 4.2 reembedding). This module instantiates only the ANNULUS
  side of the p389 general-position consumer (`9fa54d4a3`);
- localization of intersections into one chart ball, and multi-chart composition;
- framing, Stage PS, Whitney/DET, complete 4.3–5.1;
- the original theorem, which is OPEN.

Ultracode's multi-agent workflow was not used: the contract and the standing rules forbid new models and agents.
