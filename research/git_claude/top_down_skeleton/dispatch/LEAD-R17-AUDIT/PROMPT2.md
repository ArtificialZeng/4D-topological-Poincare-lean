# LEAD-R17-AUDIT — continuation 2 (the first session was cut by a provider quota after 19 minutes)

Read first, completely, and obey: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R17.md`.
Then read the lane brief `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/LEAD-R17-AUDIT/PROMPT.md`.
It is still your task, unchanged: the same targets, gate roots and boundary conditions. This file only adds the state.

- Scope (the only place you write): `/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_r17_residual_audit`
- Module prefix `RAU` as in the lane brief. HARD TIME BOX: 120 minutes from YOUR start; final message by minute 115.

## State you inherit

A session of ANOTHER model worked on this brief from 14:15Z to 14:35Z (2026-11-22) and was cut in mid-work by a quota
limit. It sent no final message. Everything it produced is on disk: `PROGRESS.md` (its log), `TRUTH.md`, `source/` with the
receipts in `build/`, the probes in `dev/probe/`, and tables under `dev/` (`master_stmt.tsv`, `master_stmt_modules.txt`, `producers.tsv`, `frame_to_lib.tsv`, `scopes.txt`, `q.sh`). Treat all of it as the work of another author: you are also
its independent reviewer. Verify a claim before you build on it — a truth verdict above all (rule 3.1 of the common rules).

What the log says (NOT yet checked by the lead): only groundwork was done. The proof closure of the master frame is too
large to walk in one probe (killed by the time cap); the STATEMENT closure of the master frame (definitions and inductive
types only, theorems excluded) was extracted: 2364 constants in 264 modules, `dev/master_stmt.tsv`; a first producer table is
in `dev/producers.tsv`. No `RESIDUALS.md`, no `COUNTS.md`, no `RAU` module exists yet. None of the six rows has a verdict.

Your order of work: check with three or four spot `#check`s that `dev/master_stmt.tsv` and `dev/producers.tsv` are what the
log says (they were produced by probes — not evidence until you have re-run one); then do the lane brief from T1, in its row
order 5, 6, 7, 4, 12, 13. Write `RESIDUALS.md` row by row AS YOU GO (a finished row is on disk before the next one starts),
so that an interrupted session still leaves finished rows.

## Rules of the continuation

- Append to `PROGRESS.md`; your first line says "continuation 2" and your model. Do not delete or rewrite the modules the
  first session built officially; if one is wrong, add a corrected module under a new name and record why. A module in
  `source/` without an official receipt is yours to finish or to move to `dev/` — `source/` must end with exit-0 receipts only.
- `HANDOFF.md` covers BOTH sessions' results, in the classes of rule 3.6 (PROVED / REDUCED / REFUTED / NOT BUILT).
- Final message, first line: `DONE` / `NOT DONE` as in the lane brief.
