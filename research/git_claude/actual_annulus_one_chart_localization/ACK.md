# ACK — CL-ACTUAL-ANNULUS-ONE-CHART-LOCALIZATION

- Contract: integration `abd86321f`, `coord/lead/tasks/CL-ACTUAL-ANNULUS-ONE-CHART-LOCALIZATION/TASK.md`.
- Owner: Claude-Q, existing session, branch `agent/claude-q`.
- NEW exclusive scope: `research/git_claude/actual_annulus_one_chart_localization/`.
- Predecessor handed off: `92f1f4d70` / `93eab82e8`.

## Target, frozen before the proof

For every original `n`, `sign`, `k`, `0<r<s<1`, ANY original chart `i : ChartIndex n` and ANY compact
`K ⊆ sourceSet i`, produce:
- finite `m`;
- compact `D j ⊆ square`;
- globally C∞ `b j`;
- `θ j` in the SAME literal `thetaL`/`thetaO` form, continuous on `D j`;

such that:
1. `b j '' D j ⊆ K`;
2. `⋃ θ j '' D j = nativeBand ⁻¹' (chartMap sign i '' (val⁻¹' K))`, an EXACT equality;
3. the full pointwise mark in chart `i`;
4. `⋃ chartMap i '' (val⁻¹' (b j '' D j)) = range nativeBand ∩ chartMap i '' (val⁻¹' K)`;
5. the same marking through the original terminal `stageBlock` to `shadow`.

An empty intersection is allowed. There is no cover, localization or differentiability input.

## Route

Take the old pieces from `92f1f4d70` (frozen clause 1). These lie in DIFFERENT charts `c j`.
1. Restrict each `D j` to the preimage of the compact, hence closed (the quotient is T2), image `chartMap i '' (val⁻¹' K)`.
2. Set `b' j := FiniteOrientationTransitions.transition sign (c j) i ∘ b j`. It is affine and globally C∞.
3. Canonical `chartMap_overlap_transition` gives EXACT coordinate equality, hence `b' j p ∈ K` and the full mark.
4. Exact coverage follows from the old `⋃ = univ`.

## Efficiency

- Environment: my `92f1f4d70` environment VERBATIM, with only the new objects prepended.
- The gate audits only the new owned modules (Kernel/std3/safety) plus direct-supplier USES.
- Pins: direct suppliers only. No 141-module census or whitelist.

Root owns old-pair protection (`actual_finite_chart_relative_avoidance`); I do not duplicate it. No new model or agent,
no push. OPEN: the original theorem, changed-`C_j` arcs, multi-chart iteration, K4 framing, Casson/DET.
