# LEAD-R17-H2-FIT — continuation 2 (the first session was cut by a provider quota after 19 minutes)

Read first, completely, and obey: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R17.md`.
Then read the lane brief `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/LEAD-R17-H2-FIT/PROMPT.md`.
It is still your task, unchanged: the same targets, gate roots and boundary conditions. This file only adds the state.

- Scope (the only place you write): `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_r17_h2_fit/t4`
- Module prefix `H2N` as in the lane brief. HARD TIME BOX: 120 minutes from YOUR start; final message by minute 115.

## State you inherit

A session of ANOTHER model worked on this brief from 14:15Z to 14:35Z (2026-11-22) and was cut in mid-work by a quota
limit. It sent no final message. Everything it produced is on disk: `PROGRESS.md` (its log), `TRUTH.md`, `source/` with the
receipts in `build/`, the probes in `dev/probe/`. Treat all of it as the work of another author: you are also
its independent reviewer. Verify a claim before you build on it — a truth verdict above all (rule 3.1 of the common rules).

NOTE THE SCOPE: you write in the nested scope `…/lead_r17_h2_fit/t4` (created by the lead; its environment sees the parent
scope's objects). The parent scope `…/lead_r17_h2_fit` is now READ-ONLY: the lead is gating it.

What the parent's log says (NOT yet checked by the lead; the gate is running): T1–T3 of the lane brief are built officially,
six modules, all exit 0: `H2NFitR2` (the certified supplier `designedFitR2`), `H2NLayoutOf` (the layout parametric in the fit
family), `H2NA2R2` (`a2_on_jointR2` and the `rfl` lemmas for the old layout), `H2NChartsR2`, `H2NSlabChartsR2`,
`H2NWallReadR2` (the marks results on R2). The session was cut while starting T4(a), probe `H2NWallChartR2`
(`dev/probe/` of the parent holds whatever exists of it). The parent's `TRUTH.md` records which certificates were found
missing at other indices and roles — read it first.

Your order of work: (1) 15 minutes at most — review the R2 supplier as an adversary: does the existence statement behind
`designedFitR2` carry EVERY certificate that T4 will need (index zero and positive indices, all four roles), and is
`a2_on_jointR2` stated on `jointLayoutR2`/`jointSlabsR2`/`jointPushR2` exactly as the lane brief requires? Write the verdict
to `TRUTH.md` in YOUR scope. If a certificate is missing, that is a further revision (R3) under rule 3.5 — say so at once in
`PROGRESS.md` and continue on R3 only if you can re-prove A2 on it in this run. (2) T4 of the lane brief, in its order
(a) wall and rim charts of the short slabs, all four roles, every index including zero; (b) collars, one height and field,
protected product bands; (c) the actual `JointMarkSupply (jointLayoutR2 O B X)` and `A3Target` on the R2 layout.

## Rules of the continuation

- Append to `PROGRESS.md`; your first line says "continuation 2" and your model. Do not delete or rewrite the modules the
  first session built officially; if one is wrong, add a corrected module under a new name and record why. A module in
  `source/` without an official receipt is yours to finish or to move to `dev/` — `source/` must end with exit-0 receipts only.
- `HANDOFF.md` covers BOTH sessions' results, in the classes of rule 3.6 (PROVED / REDUCED / REFUTED / NOT BUILT).
- New module names must differ from the parent scope's six module names (they would shadow them).
- Final message, first line: `CLOSED` only if `A3Target` on the R2 layout is PROVED; otherwise `REDUCED` with the exact remaining A3 statements.
