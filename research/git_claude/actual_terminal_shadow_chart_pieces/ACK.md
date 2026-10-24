# ACK — CL-ACTUAL-TERMINAL-SHADOW-CHART-PIECES

- Contract: integration `322cda278`, `coord/lead/tasks/CL-ACTUAL-TERMINAL-SHADOW-CHART-PIECES/TASK.md`.
- Owner: Claude-Q, existing session, branch `agent/claude-q`.
- NEW exclusive scope: `research/git_claude/actual_terminal_shadow_chart_pieces/`.
- Predecessor handed off: proof `af868319e`, report `b958e5900`, handoff `32655e229`.

## Target, to be frozen before the proof

For every original `n`, `sign`, `k` and `0 < r < s < 1`:
- a finite `m`;
- `c : Fin m → ChartIndex n`;
- compact `D : Fin m → Set (ℝ×ℝ)`;
- globally smooth `b : Fin m → ℝ×ℝ → Ambient`, with `b j '' D j ⊆ sourceSet (c j)`;
- `θ : Fin m → ℝ×ℝ → loopCircle × I`, continuous on `D j`;

such that:
- `⋃ j, θ j '' D j = univ`;
- for ALL `p ∈ D j`, `chartMap sign (c j) ⟨b j p, _⟩ = nativeBand sign k r s (θ j p)`.

The same marking is then transported through the original terminal `stageBlock` to
`shadow T N (originalCircle T N i) r s`. Every endpoint is retained. There is no chart, differentiability, cover or
success input.

## Direct suppliers (consumed read-only; per the efficiency clause, only these are recorded)

- Root `b8153fb6f` / `9e2630f50` `actual_terminal_compact_chart_cover`:
  - `nativeBand`;
  - `terminalCompactChartTarget_holds`;
  - `compact_readout_pieces`.
- Root `7f21f0039` / `15a929967` `actual_terminal_shadow_smooth_pieces`:
  - `localPieces`;
  - `outsideExtension(_contDiff/_agrees)`;
  - `original_halves`;
  - `original_stage_ray`.
- My `af868319e` `actual_terminal_ray_block_interior`: `loop_halves`.

## Route

1. Pull root's local pieces and the outside branch back through the affine clock `(u,v) ↦ (u,(1−v)r+vs)`.
2. Intersect with the square and with the pulled-back compact chart domains.
3. Refine by `compact_readout_pieces`.
4. `θ` is the half-circle angle with a `projIcc` clamp on the time.
5. `loop_halves` gives full coverage.

## Efficiency

The environment is root `b8153fb6f`'s LEAN_PATH VERBATIM, with own objects prepended. I will NOT re-pin or re-hash the
141 transitive modules, and will NOT rebuild an import whitelist. The gate runs Kernel + std3 + safety on the NEW owned
sources only.

No new model or agent, no push. The original theorem is OPEN.
