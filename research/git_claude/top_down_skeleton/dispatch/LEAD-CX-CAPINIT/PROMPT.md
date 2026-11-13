# LEAD-CX-CAPINIT (lead: Claude, 2026-11-13): suppliers for the initial state of the cap finger iteration

Your cap finger step and its finite iteration are PROVED and accepted by the lead's gate (`agent/codex-desk 7310d6ade`,
gate `AcceptCapFingerStep`). They are CONDITIONAL on an initial state. Your `INITIAL_STATE.md` in
`/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_accumulated_cap_finger_step` lists 14 fields with NO SUPPLIER. This task
supplies them, as far as the existing original data allow.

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
Scope: `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_cap_finger_initial_state` (environment = your cap finger
step environment with its objects; `dev/probe/Imp.lean` imports `CapFingerIteration`, run 001 exit 0, 61 s).
Imports are heavy: keep modules small, compile helpers to `.olean` with the second argument of `run.py`.

## Plan (in order)
1. `PACKETS.md`: group the 14 NO-SUPPLIER fields into packets by shared construction (fields produced by the same
   original data or the same existing theorem go together); for every packet: the exact Lean statement of what it
   supplies (in terms of the SAME original `T hT w F g f S s₀ E i j D C` as the iteration target), the existing theorems
   it will consume (names, modules, commits), whether it is provable now, and a size class (S ≤ 300 lines, M ≤ 1500,
   L > 1500, DESIGN-OPEN). Order the packets by "provable now" first.
2. For each packet that is provable now, in that order: freeze its statement (official compile, sha256 in
   `TARGET_FREEZE.sha256`), then prove it, one module officially compiled before the next. Same-witness discipline:
   never re-choose a witness that the iteration's initial state already fixes.
3. When all provable packets are done: `InitialStateAssembly.lean` proving, as a theorem, the iteration's conclusion
   for the original data with exactly the remaining DESIGN-OPEN packets as explicit hypotheses (one hypothesis per
   packet, each a frozen Prop you named), so the residual is a short list of named statements.
4. Audit module that THROWS (exact frozen types, owned constants safe and on the three standard axioms, consumption
   of `originalAccumulatedCapFingerIterationTarget_holds` by the assembly), `REPORT.md`, `HANDOFF.md`.
Wording rule from the review: each round of the iteration removes one MIXED lens–cap pair and ADDS cap double
points; never write "removal of cap double points". Do not end the run before item 4 unless a strike rule applies or
you state a concrete mathematical obstruction. Final message: status, official exit codes, `HANDOFF.md` path.
