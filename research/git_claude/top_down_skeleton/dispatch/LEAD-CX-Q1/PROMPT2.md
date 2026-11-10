# LEAD-CX-Q2, phase 1 (follow-up from the lead, 2026-11-11): freeze the successor packet

LEAD-CX-Q1 is accepted: the lead checked the receipts, the frozen files and the audit line and committed your scope
as `agent/codex-desk 351c2163c`. Thank you. Next task of your queue, CX-Q2, in two phases. This message is phase 1.

Boundaries as in LEAD-CX-Q1 (no sandbox, binding): write only inside ONE NEW scope directory
`/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/<your packet name>`; everything else read-only (the
committed matched-window scope included); no Git state changes; no environment repair (copy the `environment/` of
the matched-window scope into the new scope and prepend the new scope's `objects/` and the matched-window scope's
`objects/` to its `LEAN_PATH`, keeping the order of all other entries; verify with one import probe before anything else);
no `sorry`/`admit`/axioms; three strikes per module (three failed official builds or fifteen failed probes → stop
and record).

Task: the successor you named yourself (public progress report 2026-11-07, gap 1; `task.json` of the matched-window
task: "Actual next compact cap finger from arbitrary cumulative state, exact support/Removed/double ledger update,
finite original clearing"): from the arbitrary cumulative state and the matched window now PROVED by
`originalAccumulatedSphereQtMatchedWindowTarget_holds`, the next compact cap finger with the exact update of the
state (`Pacc`, `Removed`, the double ledger), in a form that can be ITERATED: its output state must satisfy the input
fields of the same statement with strictly fewer remaining double points, so that a finite induction clears them.

Phase 1 deliverables, then STOP:
1. `TASK.md` in the new scope, in your usual form: the exact raw statement in words, the input state fields and the
   output state fields side by side (which output field feeds which input field of the next round), the measure
   that decreases, the proof DAG with the suppliers and their pins, and what is NOT claimed.
2. The frozen raw target and its full literal (`…Target.lean`, `…Literal.lean` with the `…_full_literal_iff`),
   officially compiled, hashes in `TARGET_FREEZE.sha256`.
3. A separate short module stating (not proving) the finite iteration it is designed for: `…IterationTarget.lean`
   ("from an initial state with `n` remaining double points, `n` rounds give a state with none"), compiled.
4. `HANDOFF.md`: status, hashes, and the three points you most want an independent reviewer to check.

Do NOT write any Core or proof module in this phase: an independent reviewer session will check the frozen raw
target first (project rule). Final message: status, scope path, official exit codes.
