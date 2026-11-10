# LEAD-CX-Q1 (2026-11-10): finish the in-flight packet `actual_original_accumulated_sphere_qt_matched_window`

Dispatched by the lead (Claude) on the human's instruction of 2026-11-10 ("恢复 Codex"; Codex CLI, tasks assigned
by the lead, model gpt-6.1-sol, reasoning ultra, fully automatic run). You are Codex, working as a proof engineer
under the lead. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json` and
`/Users/zeng/Lean4D-worktrees/integration/coord/resumptions/20261110-claude-lead/CURRENT.md` (§1, §6.3: this task is
CX-Q1 of your queue). You do not dispatch, re-plan or control other sessions. This is a non-interactive run: nobody
can answer questions; when blocked, record the obstruction in the handoff file and stop.

This run has NO sandbox. The boundaries below are therefore binding instructions, not suggestions.

## Workspace and rules

- Write ONLY inside this scope of your own worktree:
  `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_accumulated_sphere_qt_matched_window`
  (branch `agent/codex-desk`). Everything else on this machine is read-only for you: every other scope, every other
  worktree (`integration`, `claude`, `codex`, `codex-4`, `deepseek`, …), the home directory, `/tmp` (except your own
  new scratch directory `dev/probe/` INSIDE the scope). Do not delete or overwrite any existing file of the scope:
  the frozen `source/…Target.lean`, `source/…Literal.lean`, `RAW_REVIEW.json`, `environment/environment.json`,
  `environment/build.py`, the existing receipts and objects stay byte-identical.
- Do NOT run any command that changes Git state (`commit`, `add`, `push`, `reset`, `clean`, `checkout`, `switch`,
  `stash`, `rebase`, `merge`, `worktree`, `gc`, `prune`). Read-only Git (`log`, `show`, `status`, `diff`) is fine.
  The lead reviews your files and commits them on `agent/codex-desk`.
- No network installs, no toolchain changes, no global configuration changes, no account or payment actions, no
  public push, no new models or sub-agents.
- Official Lean 4.35.0 through the scope's own `environment/build.py <Module>` only (240 s, 8 GiB, 8M heartbeats,
  the 1738 ordered LEAN_PATH entries). No dependency rebuilds. The environment file lists a few directories that
  no longer exist (`/tmp/ds27`, `/tmp/ds26fix`, …); this is harmless: the lead checked today that importing
  `…Literal`, `…Ambient` and `…Transport` together with the scope's `lean` and `LEAN_PATH` succeeds (64 s, 4.7 GiB
  peak). Do not edit `environment.json`. If a supplier you need cannot be imported with this environment, record
  the exact module and error in the handoff file and stop; do not repair environments.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms. Accepted
  axioms: `propext`, `Classical.choice`, `Quot.sound`. The original theorem `poincare_4d_topological` is INCOMPLETE
  and stays so after this task; this packet is one bridge of stage C and must be reported as exactly that.
- The frozen raw target is NOT to be changed, weakened, strengthened or re-frozen. If you find that it is false or
  unprovable from the named suppliers, write the precise obstruction (the field, a counterexample or the missing
  supplier statement) into the handoff file and stop.
- **Three strikes.** For each module: iterate in a no-receipt probe (same `lean` binary, same `LEAN_PATH`, same
  time/memory caps, source and output under `dev/probe/`, every probe log kept), and run the official `build.py`
  only when the probe passes. If the official build of ONE module fails three times (non-zero exit, watchdog kills
  included), or if you reach fifteen failed probe compiles of one module, STOP: write the state, the last error and
  your diagnosis into the handoff file and end the run. The lead then takes the module over; you do not retry.
  Never rerun a killed job unchanged (`build.py` refuses it anyway). If a module is too heavy for 240 s / 8 GiB,
  split it into smaller modules; do not raise the caps.

## State of the packet (checked by the lead today)

- Task record with the full statement design, the proof DAG (five steps) and the dependency pins:
  `/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks/CX-ORIGINAL-ACCUMULATED-SPHERE-QT-MATCHED-WINDOW-20261107/TASK.md`
  (your own text of 2026-11-07; read it first).
- Frozen and committed at `agent/codex-desk 38b9cd22b`: `source/OriginalAccumulatedSphereQtMatchedWindowTarget.lean`
  (`originalAccumulatedSphereQtMatchedWindowTarget`), `source/OriginalAccumulatedSphereQtMatchedWindowLiteral.lean`
  (`originalAccumulatedSphereQtMatchedWindowFullLiteralTarget`, `originalAccumulatedSphereQtMatchedWindow_full_literal_iff`);
  official `-001` exit 0 each; `RAW_REVIEW.json` PASS.
- Present, officially compiled, NOT committed (leave them as they are, or extend them by NEW modules):
  `source/OriginalAccumulatedSphereQtMatchedWindowAmbient.lean` (`cumulative_protected_ambient_on_same_arc`,
  `-001` exit 0) and `source/OriginalAccumulatedSphereQtMatchedWindowTransport.lean`
  (`accumulatedTerminalTransportContract`, `accumulated_terminal_transport_of_protected_detour`, `-002` exit 0).
- Missing: the assembly (steps 2, 4, 5 of the DAG and the final tuple), the literal consumer, the audit, the report.

## Deliverables, in order

1. **Assembly.** New module(s) in `source/` (suggested names `OriginalAccumulatedSphereQtMatchedWindowCore`, and
   helper modules if the elaboration budget needs a split) proving
   `originalAccumulatedSphereQtMatchedWindowTarget_holds : originalAccumulatedSphereQtMatchedWindowTarget`
   in the namespace `Poincare4D.ActualOriginalAccumulatedSphereQtMatchedWindow`, by the DAG of the task record:
   ONE call of `nativeAccumulatedSphereSafeArcTarget_holds`, ONE call of the ambient window on the SAME arc (your
   `cumulative_protected_ambient_on_same_arc`), ONE call of `originalRelativeLensGeometryTarget_holds`, your
   transport contract on the SAME `γ`, ONE call of the accepted supplied matcher on the SAME `A₂`. Same-witness
   discipline: no second choice of `γ`, `U`, `B`, `A₂`.
2. **Literal consumer.** Module `OriginalAccumulatedSphereQtMatchedWindowMain` with
   `exact_raw_original_accumulated_sphere_qt_matched_window : originalAccumulatedSphereQtMatchedWindowFullLiteralTarget`
   obtained from item 1 through the frozen `…_full_literal_iff` (pattern:
   `research/git_codex/actual_native_piping_accumulated_supplied_match/source/AccumulatedSuppliedMatchMain.lean`).
3. **Audit.** Module `OriginalAccumulatedSphereQtMatchedWindowAudit` following
   `research/git_codex/actual_native_piping_accumulated_supplied_match/source/AccumulatedSuppliedMatchAudit.lean`:
   every owned declaration of every owned module on the three standard axioms and safe; the supplier has exactly
   the frozen raw type; the literal equivalence and the literal supplier match the frozen raw target; origin checks
   of the consumed suppliers; a consumption check that follows generated auxiliary declarations (`proof_k`,
   `match_k`) for the single calls named in item 1. The audit must THROW on any violation. Add the new modules to
   nothing outside the scope.
4. **Report.** `REPORT.md` (what is proved, in the packet's own words; what is NOT claimed; every official receipt
   with exit code; every failed attempt with its reason), `VERIFICATION.json` and `verification_binder.py` in the
   pattern of the sibling packet, and `HANDOFF.md`: status (`DONE`, `PARTIAL` or `BLOCKED`), the list of all new
   or changed files with their sha256, the official receipts, the count of failed official builds per module, and
   open points for the lead's review.

Stop after item 4, or as soon as a stop rule applies. Do not start CX-Q2 or any other packet in this run.
Your final message: the status line, the handoff path, and the exit codes of the official builds.
