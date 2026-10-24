# Freeze — CL-ACTUAL-ANNULUS-ONE-CHART-LOCALIZATION

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3.
- Hashes: `TARGET_FREEZE.json`. Generator: `spec/gen_target.py`.
- The official Target is byte-identical to probe run `001-TargetProbe`.
- Only import: root's sealed `TerminalCompactChartMain` (`b8153fb6f`). No new definitions.

## The target `annulusOneChartLocalizationTarget`

**Clause (1).** For every original `n`, `sign`, `k` with `0 < r < s < 1`, ANY `i : ChartIndex n` and ANY compact
`K ⊆ sourceSet i`, there exist `m` and, indexed by `Fin m`:
- compact `D j ⊆ [0,1]²`;
- globally C∞ `b j`;
- `θ j`, continuous on `D j`, in the literal `u/2` or `(1+u)/2` form;
- `hb : b j p ∈ sourceSet i`;

with:
- `b j '' D j ⊆ K`;
- `⋃ θ j '' D j = nativeBand ⁻¹' (chartMap sign i '' (val⁻¹' K))`, an EXACT equality;
- for ALL `p ∈ D j`: `chartMap sign i ⟨b j p,_⟩ = nativeBand (θ j p)`;
- `⋃ chartMap i '' (val⁻¹' (b j '' D j)) = range nativeBand ∩ chartMap i '' (val⁻¹' K)`.

**Clause (2).** The same for a terminal port of the SAME Stage, with the marking
`stageBlock (chartMap i ⟨b j p,_⟩) = shadow T N (originalCircle T N q) r s (θ j p)`.

An empty intersection is allowed. The chart `i` and the compact `K` are the consumer's choice, not success inputs.
There is no cover, localization or differentiability input.
