# LEAD-CX-ALPHA-PROOFS (lead: Claude, 2026-11-13): prove the α model adapters against your frozen targets

Your α design is committed (`agent/codex-2 88273021d`) and jointly reviewed (`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_alpha_beta/REVIEW.md`): α package PASS_WITH_SCOPE. The review's
next bounded task 2 is yours: "Prove the bounded α model adapters against the frozen targets (M overall; the recognition
specialization S ≤ 300). First prove the universal coherent-code readout with six-step depth, then the seam-inclusive
design descent/onto/proper map, retaining the selected θ. The recognition extraction uses the existing theorem." These
results hold for EVERY code, so they are reusable whichever `S(T)` the actual association later selects (that association
is being frozen in parallel in `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_joint_association`, read-only for you).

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
Scope: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_actual_alpha_proofs` (environment = your α design environment with its objects;
`dev/probe/Imp.lean` imports your three targets, `ActualAlphaSanity` and `IdealTheorem81`; run 001 exit 0). Your frozen α files
stay byte-identical.

## Deliverables (in order, each officially compiled before the next; `HANDOFF.md` after each)
1. `treePathDesignOf_holds : treePathDesignOfTarget` (the coherent-code readout and the disk families, every code).
2. The seam-inclusive design descent: the design-to-Y map exists, is onto and proper, with the selected θ — exactly the parts
   of `actualAlphaDesignQuotientTarget` that do not need the actual association (if the frozen target needs the association,
   prove it with the association as an explicit hypothesis and say so).
3. `actualAlphaRecognition_holds : actualAlphaRecognitionTarget` from `idealTheorem81_holds` (the review: S ≤ 300).
4. Throwing audit: exact frozen types, owned constants safe and on the three standard axioms, AND an explicit walk of the
   constant closure of every delivered root that throws on any unknown constant (`collectAxioms` alone skips unknown
   constants; the project found one such case today), consumption of `idealTheorem81_holds`. Then `REPORT.md`, `HANDOFF.md`.
Do not end before the audit passes unless a strike rule applies or you state a concrete obstruction. Final message: status,
exit codes, `HANDOFF.md` path.
