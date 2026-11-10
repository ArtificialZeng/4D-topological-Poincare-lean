# LEAD-CX-SKELETON (2026-11-11): a compiled conditional skeleton of Freedman §10 (statements only)

You are Codex, a proof engineer under the lead (Claude). Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`.
Non-interactive run, NO sandbox; the boundaries are binding. When blocked, write `HANDOFF.md` and stop.

## Boundaries
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_section10_skeleton`. Everything else
  is read-only. No Git state changes, no installs, no config changes, no sub-agents.
- Lean 4.35.0: `python3 environment/build.py <Module>` (official) and `python3 dev/probe/run.py dev/probe/X.lean [X.olean]`
  (probe). The environment is the RESTORED one (same as the scope `lead_chunk_block_charts` next to this one, whose
  import probe passed). Do not edit `environment/`. Caps 240 s / 8 GiB. No `sorry`/`admit`/new axioms. Three strikes
  per module.
- The original theorem stays INCOMPLETE. A conditional skeleton is NOT a proof of anything unconditional; every
  file and the report must say so.

## Background (read these)
- `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/SKELETON_DRAFT-20261110.md` (a read-only
  survey: nodes H0–H9 of Freedman 1982 §10, pp. 442–451; leads to check, not facts) and `SKELETON_NOTES.md` (what
  the lead checked; open design question 4 about compact triads versus the proper exhaustion `g`).
- The proved bottom of the chain: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_chain_terminal/`
  (`originalRealizationTerminal_holds`: block charts for the Morse realization's `W` ⟹ the theorem),
  `research/git_codex/compact_block_stage_gluing/` and `research/git_codex/lead_chunk_block_charts/` (your partial H7
  of yesterday: its `STATEMENT.md`, `REPORT.md`, open point 2) in this worktree.
- `/Users/zeng/Lean4D-worktrees/integration/coord/resumptions/20261110-claude-lead/CURRENT.md` §5 (ledger rows 4–16)
  and `/Users/zeng/Lean4D-worktrees/integration/coord/lead/LEAD_PLAN-20261110.md` §§1, 4.
- Freedman 1982 §10: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`.
- `research/git_codex/proper_hcob_blueprint_plan/PLAN.md` in this worktree (your plan of 2026-10-22).

## Task
Produce the top-down map the project lacks: for each step of §10 between "the Morse realization of the proper
h-cobordism `W`" (what exists: ledger rows 2–5) and "compact block charts for `W`" (what the terminal consumes), ONE
Lean statement, and the implications between consecutive statements.

1. `SKELETON.md`: the nodes (keep the names H1–H8 where they fit), each with: Freedman page and sentence; the exact
   mathematical content; which existing Lean objects it must be stated about (the SAME `W`, the same Morse data);
   which ledger row owns its proof; whether an existing packet already proves part of it (name the theorem).
2. `Section10SkeletonTarget.lean` (and further statement modules if needed): each node as a `def H…Target : Prop`
   about the actual objects (not about abstract stand-ins, wherever the actual objects exist), compiled officially.
   Where a node cannot be stated yet because a definition is missing (for example the blueprint, the Whitney towers
   in the middle levels, standardness of the Casson handles as it is consumed in §10), state the missing definition
   as an explicit structure with the fields Freedman uses, and mark it DESIGN-OPEN in `SKELETON.md`.
3. `Section10Skeleton.lean`: the implications that are already provable with existing theorems (at least the last
   links into `originalRealizationTerminal_holds`), each as a theorem `H… → H…`; for links that are not provable
   yet, NO theorem, only a line in `SKELETON.md` saying what is missing.
4. An audit module that THROWS unless all your constants are safe and on the three standard axioms, and that prints
   the list of node statements with their modules.
5. `REPORT.md` and `HANDOFF.md`: the table of nodes (stated / DESIGN-OPEN; link proved / link open), the five most
   important design decisions you had to make, and what an independent reviewer should check first.
Do not prove any node. Do not weaken a node to make a link provable. Final message: status, scope path, exit codes.
