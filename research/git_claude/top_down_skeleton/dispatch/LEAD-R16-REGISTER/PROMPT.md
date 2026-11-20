# LEAD-R16-REGISTER (time box: 70 minutes) — refresh the obligation register against the present integration head

Read `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R16.md` first; it is binding.
Scope (write only here): `/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_obligation_register` — new files with the
suffix `_20261121` only; do not modify the files of 2026-11-16. Read-only task: no Lean builds.

You built this register (262 entries; 191 open on 2026-11-16) and the leaf inventory. Since then integration advanced by 250 commits
(`45bfc863c0..32ca0c1273`, 213 new or changed scopes) and there is unintegrated author work. Deliver:
1. `REGISTER_20261121.md` + `obligations_20261121.json`: for EVERY one of the 262 entries its state now (PROVED unconditional /
   CONDITIONAL / FROZEN-OPEN / DESIGN-OPEN / NOT STATED / UNKNOWN / REFUTED-OR-OBSTRUCTED), with path:line evidence in the
   integration tree (theorem name, the module, the build receipt if present). Entries that changed since 2026-11-16 are listed first.
   Add NEW entries for statements introduced since then that are open and have a consumer (do not register results nobody consumes).
2. `CHANGES_20261121.md` (≤ 120 lines): what closed, what was reduced (to which named statement), what was found false or
   obstructed (e.g. the B7a rim-rank result, `Row4Design.not_nonempty_graft_of_root_seam`, the non-embeddable I3b disk), and for
   each obstruction which frozen statement or design it invalidates.
3. `NEXT_20261121.md` (≤ 80 lines): the twenty open statements closest to closing, each with: exact Lean name and file, what is
   already proved towards it, the named residual, the scope and worktree holding the latest work (including unintegrated WIP), and
   its consumer chain up to a ledger row or an H-stage.
4. `COUNTS_20261121.md`: the same tables as `SUMMARY.md` (per ledger row and per module) for the new state, and the delta.
Never upgrade a state without evidence you opened. An entry you cannot resolve stays as it was and is listed under "not rechecked".
