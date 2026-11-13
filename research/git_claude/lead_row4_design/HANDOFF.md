# HANDOFF — LEAD-CL-ROW4-DESIGN (Claude, 2026-11-13) — FINAL

Scope: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_row4_design`. Original theorem INCOMPLETE.
No revision-2 row-4 target is proved; all reductions are conditional on 14 unproved frozen leaves.

## Files
- `SPEC.md` — paper map and four findings (§0). Read §0 first.
- `source/R4DStatements.lean` — FROZEN (`STATEMENT_FREEZE.sha256`, hash `25b5ce67…`, receipt `R4DStatements-002`).
- `source/R4DAssembly.lean` — proved leaves and conditional reductions (`row4_of_leaves` is the summary theorem).
- `source/R4DSanity.lean`, `source/R4DAudit.lean`.
- `PROOF_DAG.md` — leaves, sizes, who can take what, known weak points (§5).
- `REPORT.md` — exactly what is proved and what is not.

## Official exits (all 0)
`R4DStatements-001`, `R4DAssembly-001`, `R4DSanity-001` (superseded by the `rootPortOf` rewrite),
`R4DStatements-002`, `R4DAssembly-002`, `R4DSanity-002`, `R4DAudit-001`.
Rebuild order: `R4DStatements`, `R4DAssembly`, `R4DSanity`, `R4DAudit`.

## Decisions waiting for the lead
1. Rows 5–8 should consume `theorem44Strong` (agreement at all indices ≤ 2), not `R2.theorem44Target`: the frozen
   revision-2 targets do not chain (SPEC §0.1).
2. `a9Target` is stronger than `R2.row3AlgebraicDualTarget` (charts compatible with `G.smoothStage`, normal crossings).
   The row-3 geometry worker should be given `a9Target`'s extra clauses now.
3. Before any worker starts B4a/B4b/B8c/B9/B10: commission the general-position layer (PROOF_DAG §4.2) and the
   design of B5.2. Without them those leaves cannot start.
4. `terminalRow4Reduction` is only a Prop; its route needs `SubTower`/`Graft` for `TerminalTower` (not frozen).

## Startable now
Tree and topological half of B7a (`subTowerTarget`) by Codex; Mathlib tasks d1–d3 of PROOF_DAG §3 by DeepSeek.

## Not done / not checked
- No leaf proved; no instance of any leaf; leaves' truth is ARGUED (weak points in PROOF_DAG §5).
- `GeometricDualMeridian.*` was located by reading the source; its namespace was not resolved in a probe.
- No independent review of this package.
