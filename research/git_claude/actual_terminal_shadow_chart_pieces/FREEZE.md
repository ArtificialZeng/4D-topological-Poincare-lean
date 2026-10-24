# Freeze — CL-ACTUAL-TERMINAL-SHADOW-CHART-PIECES

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3.
- Hashes: `TARGET_FREEZE.json`. Generator: `spec/gen_target.py`.
- The official Target is byte-identical to probe run `001-TargetProbe`.
- Only import: root's sealed `TerminalCompactChartMain` (`b8153fb6f`). No new definitions.

## The target `terminalShadowChartPiecesTarget`

Its only premises are `0 < r < s < 1`.

**Clause (1): the original block.** For every `n`, `sign`, `k` there exist `m` and, indexed by `Fin m`:
- canonical `c`, compact `D` and GLOBALLY `ContDiff ℝ ∞` maps `b`;
- `θ`, continuous on `D`;
- `hb : b j '' D j ⊆ sourceSet (c j)`;

such that:
- `⋃ j, θ j '' D j = univ`, the WHOLE `loopCircle × I`, so every endpoint and both seams are retained;
- every `D j ⊆ [0,1]²`;
- each `θ j` is literally `(↑(u/2), projIcc v)` or `(↑((1+u)/2), projIcc v)`;
- for ALL `p ∈ D j`: `chartMap sign (c j) ⟨b j p, hb⟩ = nativeBand sign k r s (θ j p)`.

**Clause (2): the SAME Stage.** The same data for `T`, `N` and a terminal port `i`, with
`stageBlock T N N le_rfl i.1 (chartMap (T.sign N i.1) (c j) ⟨b j p, hb⟩) = shadow T N (originalCircle T N i) r s (θ j p)`.

There is no chart, differentiability, cover or success input, and no replacement annulus.

**NOT claimed:** changed `C_j` arcs, localization, framing, Whitney, DET, complete 4.3.
