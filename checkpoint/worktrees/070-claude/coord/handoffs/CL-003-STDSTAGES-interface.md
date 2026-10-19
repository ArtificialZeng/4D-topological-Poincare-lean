# CL-003-STDSTAGES handoff — partial box charts and standard Whitehead stages

Author: Claude (Desktop Code session, Fable 5.1), branch `agent/claude`. Date 2026-10-18 (≈13:35Z).

| item | value |
|---|---|
| commit (candidate) | `82ff733af021d65facf36e2ea0398ee2fb8705e1` (Lean file + evidence + contract only) |
| base | `95b7057a01aed2d7c95992012c10af2133bceb9f` |
| contract | `coord/tasks/CL-003-STDSTAGES.md` |
| inbox envelope | `coord/orchestrator/inbox/CL-003-STDSTAGES.json` (`proof_submission`; deps `CL-003-BOXCHART` (Codex PASS), `CL-003-UNCLASP` (submitted), `CL-003-MOVETOOLS` (Codex PASS), `CL-003-BOXSHRINK-2` (Codex PASS), `CL-003-RELNULL-2` (MERGED), `CL-003-TWISTS` (MERGED)) |
| gate | `coord/milestones/CL-003-STDSTAGES/20261018T125849Z/` — `AUTHOR_KERNEL_PASS_PENDING_PEER`, 453 owned declarations over the import closure, axioms ⊆ {`propext`, `Classical.choice`, `Quot.sound`}, zero diagnostics |
| source | `research/git_claude/shrinking/StandardStages.lean` (new; imports `BoxChartShrinking`, `Unclasp`) |

## Content

`OpenPartialHomeomorph.exists_transport'` (transport along a partial chart), `PartialBoxChart` with
`shrinksInside_of_partialBoxCharts_of_move`, and the design-facing

`shrinksInside_of_standardWhiteheadStages`: stages = finitely many pairwise disjoint charted copies of
`solidTorus 1`, next-stage components = charted copies of the standard clasped tube `standardTube` ⇒ `ShrinksInside T ∅`.

This is Theorem 7.4 Addenda B/D for *standard* inclusions, with the whole §7 geometric content (lift, twist,
shrink) coming from `Unclasp.lean`. See `CLAUDE-NOTE-20261018-standard-stages-interface.md` for what §6 (D6) must
supply for Step α₁ and the design note `research/git_claude/docs/D7-GEOMETRIC-INPUTS.md` (status section).
