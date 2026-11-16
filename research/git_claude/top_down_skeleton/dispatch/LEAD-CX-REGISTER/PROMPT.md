# LEAD-CX-REGISTER (lead: Claude, 2026-11-16): the register of open obligations between today's state and `poincare_4d_topological`

You are Codex, an AUDITOR under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional topological
Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox; boundaries
binding. You prove nothing and design nothing: you READ and TABULATE. Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_obligation_register`. Everything else is read-only. No Git
  commands that change state, no installs, no Lean builds, no sub-agents, no network.
- HARD OUTPUT CAP: no tool output above 8 KB (`grep -n`/`sed -n` ≤ 60 lines; never `cat` whole files). Write `HANDOFF.md` early and after every
  section, so an interruption loses nothing.
- Never guess. Every status you record carries its evidence: a lead gate name (directory under
  `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/lead_accept/`), or `file:line` of the theorem, or `file:line` of the document that says
  it is open. If you cannot find evidence, the status is `UNKNOWN` and you say where you looked.

## Why
The human judges progress by one fixed table (the 16-row ledger in
`/Users/zeng/Lean4D-worktrees/integration/coord/resumptions/20261114-checkpoint/CHECKPOINT.md` §4). Its percentages are estimates. The lead needs
the countable truth underneath: the complete list of obligations that are still open on the path from the terminal conditional theorem to the
original theorem, each with its state, so that every later report can say "N of M closed" per ledger row.

## Sources (read in this order; follow their pointers)
1. The checkpoint file above (§3 what is proved, §4 ledger, §5 queue) and `integration/coord/lead/STATUS_BOARD.md`.
2. `integration/coord/resumptions/20261110-claude-lead/CURRENT.md` (§5: the older 14/16-row ledger and the terminal theorem
   `poincare_of_actual_bare_proper_product`, whose remaining hypothesis is the proper h-cobordism product) and
   `integration/docs/CLAUDE_LEADER_HANDOFF.md` (route map).
3. §10: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_skeleton_r3/MAP.md`, `SKELETON_R3.md`; the designs and their
   `PROOF_DAG.md`/`OWNER_EDITS*.md`/`HANDOFF.md`: `claude-q/research/git_claude/lead_h1_handle_leaf`, `lead_h1_exchanges`,
   `lead_h1_analytic_suppliers`, `lead_h2_export_r5`, `lead_h3_design` (revision 4), `lead_h45_design`, `lead_h6_one_chunk`;
   `codex-3/research/git_codex/lead_h456_migration`, `lead_review_h3_r4`, `lead_h1_handle_assembly`.
4. Theorem 5.1 chain (rows 1–8) and its consumers: `codex-3/research/git_codex/lead_placement_contract_r3`,
   `claude-q/research/git_claude/lead_thm51_rows34`, `codex-2/research/git_codex/lead_thm51_rows34_r2`, `claude-q/research/git_claude/lead_row4_design`,
   `codex/research/git_codex/lead_row4_general_position`, `claude-q/research/git_claude/lead_smooth_stage`,
   `codex-2/research/git_codex/lead_stage_base_assembly`, `codex-4/research/git_codex/lead_parent_collar_a2`, and the row-5…8 scopes you find by
   `ls` of `*/research/git_codex/lead_*` and `*/research/git_claude/lead_*` (names with `row`, `corrected`, `spines`, `prefix`, `collar`).
5. Infinite design / α–β: `claude/research/git_claude/ideal_*`, `claude-q/research/git_claude/lead_beta_*`, `codex-2/research/git_codex/lead_actual_alpha_proofs`,
   `lead_beta_*`, the joint association contract (grep `association`), and the memory of what is missing: "the actual comparison", "β side".

## Deliverables
1. `OBLIGATIONS.md`: one table per ledger row (1–16; put §10 items under rows 15–16 with sub-rows H1…H7, and Theorem 5.1 items under row 8 with
   sub-rows 1…8). Columns: `id` | Lean name of the statement (or `NOT STATED IN LEAN`) | scope path | state ∈ {PROVED (unconditional),
   CONDITIONAL (list the hypotheses by id), FROZEN-OPEN, DESIGN-OPEN, NOT STATED, UNKNOWN} | evidence | depends on (ids) | size from the
   source document (S/M/L/XL or `none given`). Do not re-estimate sizes.
2. `CRITICAL_PATH.md`: starting from the terminal conditional theorem, the chain of implications down to leaves, as an indented tree with the
   same ids; mark every edge whose implication is itself unproved; list separately the obligations that are NOT STATED IN LEAN at all (true
   design gaps).
3. `SUMMARY.md` (≤ 80 lines): per ledger row the counts (PROVED / CONDITIONAL / FROZEN-OPEN / DESIGN-OPEN / NOT STATED / UNKNOWN), the ten
   largest open items by the source sizes, and every inconsistency you found between documents (e.g. the board says proved, the scope says
   conditional).
4. `obligations.json` (the same table, machine-readable), `HANDOFF.md`.
Final message (≤ 30 lines): the counts per ledger row, the number of true design gaps, the path of `SUMMARY.md`.
