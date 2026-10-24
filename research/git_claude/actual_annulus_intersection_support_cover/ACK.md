# ACK — CL-ACTUAL-ANNULUS-INTERSECTION-SUPPORT-COVER

- Contract: integration `74a8afcea`, `coord/lead/tasks/CL-ACTUAL-ANNULUS-INTERSECTION-SUPPORT-COVER/TASK.md`.
- Owner: Claude-Q, existing session, branch `agent/claude-q`.
- NEW exclusive scope: `research/git_claude/actual_annulus_intersection_support_cover/`.
- Predecessor handed off: `cf1c23d39` / `984b6c7dd`.

## Target, frozen before the proof

For every original `n`, `sign`, `k` with `0<r<s<1`, ANY compact `A` in the original quotient and ANY OPEN `U` with
`A ∩ range nativeBand ⊆ U`, produce:
- finite `m`;
- charts `i j`, centres `c j`, and radii `0 < ρ₁ j < ρ₂ j < ρ₃ j`;

with:
1. `closedBall (c j) (ρ₃ j) ⊆ sourceSet (i j)`;
2. the outer chart image lies in `U`;
3. `A ∩ range nativeBand ⊆ ⋃ j, chartMap (i j) '' (val⁻¹' ball (c j) (ρ₁ j))`;
4. each outer image is compact and disjoint from the WHOLE `boundarySet`;
5. `cf1c23d39` `block_local` instantiated at every outer closed ball, with exact parameter coverage and the original
   mark.

`m = 0` and empty intersections are allowed. The only premise is the permitted-open-set condition.

## Route

1. `range nativeBand` is compact, so the intersection `Z` is compact.
2. Each point is interior by my `af868319e` `ray_not_mem`; canonical `exists_chartMap` gives a chart.
3. Pull `U` back into the chart's OPEN source and choose a margin ball, with radii `S/4`, `S/2`, `S`.
4. Take a Mathlib finite subcover (`IsCompact.elim_finite_subcover`) and reindex by `Fin m`.
5. Use canonical `chartMap_not_mem_boundary` and my `isCompact_chartImage`, then `block_local`.

## Efficiency

- Environment: my `cf1c23d39` environment VERBATIM, with only new objects prepended.
- Gate: owned Kernel/std3/safety plus direct USES.
- Pins: direct suppliers only. No 141-module census.

Root owns relative clearing and smooth-piece maintenance; I do not duplicate them. No new model or agent, no push.
OPEN: multi-chart iteration, changed-`C_j` arcs, framing, 4.2/4.3, infinite Casson, DET.
