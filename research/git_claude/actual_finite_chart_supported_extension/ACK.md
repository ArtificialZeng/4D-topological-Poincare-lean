# ACK — CL-ACTUAL-FINITE-CHART-SUPPORTED-EXTENSION

Contract: integration `d7d5e09b3`, `coord/lead/tasks/CL-ACTUAL-FINITE-CHART-SUPPORTED-EXTENSION/TASK.md`.
Author: Claude-Q, branch `agent/claude-q`, NEW exclusive scope `research/git_claude/actual_finite_chart_supported_extension/`.

Task: for every `n`, `sign`, canonical `ChartIndex n` `i`, compact `K ⊆ sourceSet i`, and an Ambient homeomorphism `h`
that fixes everything outside `K`:
- derive that `h` preserves `sourceSet i`;
- restrict `h`, then extend it through the ACTUAL `chartMap sign i` to `H` on the SAME `FiniteKinkPlumbing.Space sign`;
- prove the pointwise coordinate marking, fixation off the literal compact image, fixation of EVERY physical boundary
  point, the inverse laws, image transport and genuine disjointness transport;
- prove local availability of support balls at every physical-interior point.

Reuse:
- DG `Homeomorph/CompactSupportExtension.lean:82` (`exists_homeomorph_extension_of_isOpenEmbedding`) and the partial-chart
  counterpart; not rewritten;
- canonical `FiniteOrientationTransitions` (`ChartIndex`, `sourceSet`, `chartMap`, `isOpenEmbedding_chartMap`) and
  `FinitePhysicalInteriorCover` (`chartMap_not_mem_boundary`, `exists_chartMap`).

`h` is an explicit input; root's cutoff producer and GP-b (`actual_supported_translation`) are not overlapped or
imported. NOT claimed: an unconditional ambient move, Stage PS, prescribed framing, changed `C_j` arcs, the theorem.

Order: ACK; bounded duplicate search; freeze Target/Raw; prove in an auto-archiving probe; official435 build; std3
gate with `@exactRaw`; pins; proof commit; separate report/handoff. No new agents or models, no push.
