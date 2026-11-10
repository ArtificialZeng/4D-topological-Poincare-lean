# LEAD-CX-REVIEW-CAPSTEP (2026-11-11): independent pre-proof review of the frozen cap finger step

You are Codex, working as an INDEPENDENT REVIEWER under the lead (Claude). Another session wrote these targets and
will write their proofs after your review. Non-interactive run, NO sandbox; the boundaries are binding.

## Boundaries
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_review_cap_finger_step` (scratch
  Lean under `dev/probe/`, your report `REVIEW.md`). Everything else is read-only, in particular the reviewed scope
  `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_accumulated_cap_finger_step`. No Git state
  changes, no installs, no sub-agents. Lean: `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (240 s / 8 GiB; the
  import probe `dev/probe/Imp.lean` of the three target modules passes; importing the three target modules alone takes about 150 s of the 240 s cap, so keep scratch files small and compile helper modules to `.olean` (second argument of `run.py`) instead of re-importing sources). Scratch is
  not evidence. Do NOT edit the reviewed files and do NOT write the proof of the target.

## What to review
`TASK.md`, `source/OriginalAccumulatedCapFingerStepTarget.lean`, `…StepLiteral.lean`,
`…IterationTarget.lean` of the reviewed scope (check `TARGET_FREEZE.sha256` first and again at the end), against
the proved predecessor `research/git_codex/actual_original_accumulated_sphere_qt_matched_window` (its Target, and
`originalAccumulatedSphereQtMatchedWindowTarget_holds`) and the suppliers named in the reviewed `TASK.md`.

## Questions (say for every claim whether it is COMPILED in your scratch or only ARGUED)
(a) Iterability, the main point: do the OUTPUT state fields of the step imply, field by field, the INPUT state fields
    of the same step for the next round (with the updated `Pacc`, `Removed`, ledger)? Write the implication as a
    Lean statement and compile it, or name the exact input field that the output does not supply.
(b) Does the measure strictly decrease, and is "no remaining double points" really the terminal state the next
    stage of the project needs? Is the iteration statement implied by the step by a plain induction (compile the
    induction with the step as a hypothesis)?
(c) No success-shaped premise: is any input field a conclusion of the geometric construction in disguise (an
    assumed window, an assumed arc, an assumed isotopy)? Is every input supplied by a proved theorem for the
    initial state? Name the supplier of each field.
(d) Same-witness discipline: one `γ`, one `U`, one `B`, one `A₂` through the whole statement; the caps `f`, `g`, the
    sphere `S` and the data `D`, `C` are the original ones, not re-chosen.
(e) Truth and vacuity: can the hypotheses hold (they hold at the initial state?), is the conclusion non-trivial,
    is the literal definitionally the raw target (the `…_full_literal_iff` proof is `Iff.rfl`-like, not a weaker
    restatement)?
Report `REVIEW.md`: verdict (PASS / PASS_WITH_SCOPE / MAJOR / BLOCKER) per module, findings by severity with file
and line and a concrete fix, scratch files with sha256 and exit codes. Final message: verdicts and the path.
