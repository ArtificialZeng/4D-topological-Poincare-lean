# LEAD-CX-ROWS-SURVEY (lead: Claude, 2026-11-13): the real state of ledger rows 4, 12, 13 and 14

You are Codex, working for the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run; nobody answers
questions. This is a READ-ONLY SURVEY: you write documents and, at most, small Lean files that only `#check` names
(no proofs, no frozen targets).

## Boundaries (no sandbox; binding)
- Write ONLY inside the scope named below. Everything else on this machine is read-only. No Git commands that change
  state (add, commit, push, reset, clean, checkout, switch, stash, rebase, merge, worktree). No installs, no
  toolchain, environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official, receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe, no receipt; iterate there first). The environment of the
  scope is prepared and tested by the lead: `dev/probe/Imp.lean` passed (run 001 or later, exit 0). Do not edit
  `environment/`. Caps 240 s / 8 GiB per module: split modules, never raise caps.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms. Accepted axioms:
  `propext`, `Classical.choice`, `Quot.sound`. Never change a frozen file of another scope.
- Three strikes: at most three failed OFFICIAL builds and fifteen failed probes per module; then stop that module,
  write the last error and your diagnosis into `HANDOFF.md`, and finish whatever does not depend on it.
- The original theorem `poincare_4d_topological` is INCOMPLETE and stays so. Report exactly what is proved; a
  conditional statement is never reported as unconditional.
- Keep `HANDOFF.md` current after every finished item (status DONE / PARTIAL / BLOCKED, sha256 of every file you
  created, official receipts with exit codes, failed-build counts), so an interrupted run is usable.
Scope: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_rows_survey` (environment = the restored top-chain environment;
`dev/probe/Imp.lean` imports `OriginalRealizationTerminal`, run 001 exit 0). Use the probe only to confirm that cited
declarations exist and have the claimed types (`#check`); never build anything heavy.

## Why
The project ledger (`/Users/zeng/Lean4D-worktrees/integration/coord/resumptions/20261110-claude-lead/CURRENT.md` §5) still carries Codex's own
estimates of 2026-11-07 for these rows: row 4 "Morse, level bands, countable attachment on the same W" 70% (open:
global assembly); row 12 "Actual 2/3-handle finite geometric cancellation" 55%; row 13 "Proper infinite cancellation
and product on the same W" 20%; row 14 "Final unconditional theorem, unified build" ~15%. The same kind of survey for
row 8 (`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract/ROW8_STATE.md`) showed that its 82% measured preparation
only. The lead needs the same honesty for rows 4, 12, 13, 14 before planning them.

## Read first
- The §10 skeleton and its map: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_section10_skeleton/` (revisions 1–3; `revision3/`)
  and the two reviews `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_review_skeleton/REVIEW.md`,
  `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_triad_r2/REVIEW.md` (a third review is running now; do not wait for it).
- The proved terminal: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_chain_terminal/` (block charts for the Morse realization's
  `W` ⟹ the theorem) and the compact block-chart gluing in `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/compact_block_stage_gluing/`.
- The Morse realization: `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/actual_original_countable_morse_decomposition/`
  (`OriginalRealization U`, `exists_original_countable_morse_decomposition`).
- Find the packets of rows 12 and 13 yourself under `/Users/zeng/Lean4D-worktrees/integration/research/` and in the five Codex worktrees'
  `research/git_codex/` (the cancellation packets: names such as `relative_cancellation`, `two_handle`, `three_handle`,
  `pair_lower_block`, `replacement_lower_identification`, `moved_whole_three_handle`, `proper_exhaustion_product`;
  the lead's memory index lists commits for several of them, e.g. relative cancellation assembly `afb918990`).

## Deliverable: `ROWS_STATE.md` (then stop)
For each of rows 4, 12, 13, 14, a table: | Field or step of Freedman's argument (page, line) | Existing proved Lean
declaration (exact name, module, commit, its hypotheses in one line) | Is it about the SAME `W` / the SAME Morse data
as `OriginalRealization U`, or an abstract stand-in? | Exact remaining obligation |. Then per row: an honest percentage
"proved on the actual objects" with the reason, the single next statement to freeze (Lean text where the objects
exist), its inputs that exist, and a size class (S ≤ 300 lines, M ≤ 1500, L > 1500, DESIGN-OPEN). Last: which of these
next statements a weaker prover could do from a written plan (Mathlib-level or point-set only), if any.
`HANDOFF.md`: status and sha256 of what you wrote. Final message: one line per row (percentage, next statement) and
the path of `ROWS_STATE.md`.
