# LEAD-CX-Q2, phase 2 (follow-up from the lead, 2026-11-11): prove the frozen cap finger step and its iteration

The independent review is done: `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_review_cap_finger_step/REVIEW.md`
(read it first). Verdicts: step PASS_WITH_SCOPE, literal PASS, iteration PASS_WITH_SCOPE; no blocker, no major
finding in the conditional interfaces. Your phase 1 scope is committed as `agent/codex-desk 8d09c6ff2`.
Dispositions of the lead:
- Finding 1 (the initial state is assumed, not supplied): ACCEPTED as scope; see item 4 below. Nothing in this
  packet may be reported as an unconditional application to the original data.
- Finding 2 (the decreasing set consists of mixed lens–cap pairs; a finger ADDS cap double points): ACCEPTED. Use
  that wording in every report; never write "removal of cap double points".
- Finding 3 (no final signed chart ledger in the state): recorded; no change to the frozen statements.
- Finding 4 (the reviewer's exact-type probes hit the 240 s cap): the proof modules must stay under the caps.
  Split: no module may import more than it needs; put heavy consumers in separate modules.

Phase 2, same scope `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_accumulated_cap_finger_step`,
same boundaries (no sandbox, binding; write only there; no Git state changes; no environment repair; no
`sorry`/`admit`/axioms; three strikes per module). The frozen files stay byte-identical (`TARGET_FREEZE.sha256`).
1. The supplier of the frozen raw step target (your DAG: the matched window
   `originalAccumulatedSphereQtMatchedWindowTarget_holds`, the compact cap clearance, the ledger update), in
   modules that each compile under the caps.
2. The literal consumer through the frozen `…_full_literal_iff`.
3. The supplier of the frozen iteration target by induction on the number of remaining mixed pairs, with the step
   as its only geometric input.
4. `INITIAL_STATE.md`: for every field of the initial state of the iteration: the proved theorem that supplies it
   for the original data (name, module, commit), or "NO SUPPLIER" with the exact statement that would have to be
   proved. This list defines the next packets; do not start them.
5. Audits (throwing): exact frozen types; owned constants safe and on the three standard axioms; single-call
   consumption of the named suppliers; then `REPORT.md`, `HANDOFF.md`.
Work in the order 1–5, each module officially compiled before the next, `HANDOFF.md` updated after each. Do not end
the run before the audits pass, unless a three-strikes rule applies or you can state a concrete mathematical
obstruction (then record it precisely and finish every item that does not depend on it).
Final message: status, official exit codes, `HANDOFF.md` path.
