# LEAD-CX-JOINT-ASSOC (lead: Claude, 2026-11-13): the shared association T ↦ S(T) and the α/β meeting contract

Your β design is committed (`agent/claude-q c9c6294d4`). The joint review of the α and β designs (`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_alpha_beta/REVIEW.md`, read it
completely first) says: both halves PASS_WITH_SCOPE, the meeting equations agree, but the shared actual association
`T ↦ S(T)`, the disk choices and the collar binding are open (MAJOR for the joint contract). This task is the review's
next bounded task 1: freeze the shared association/readout and meeting contract. Statement package only (size M); the
geometric producer stays a named open statement.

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
Scope: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_joint_association`. Its environment is NEW: the project's unified environment
(`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_unified_environment/environment/repaired.json`, which imports the ideal and the actual
side together) with the α design, β design and placement objects appended; `dev/probe/Imp.lean` imports
`ActualAlphaDesignQuotientTarget`, `ActualBetaCommonQuotientTarget`, `ControlledSBPlacementTargetR2`, `IdealTheorem81` (run 002
exit 0). So for the first time both halves can be stated in ONE file: use that.

## Deliverables (in order; stop after 4)
1. `SPEC.md`: the association datum as Freedman uses it (the tree of the Casson handle, its six-stage packages, the ordered
   generators, the sibling tails, the Cantor-code readout), each with page/line; the review's list of what both halves
   consume; the collar binding.
2. Frozen statement modules (official compile, sha256 in `TARGET_FREEZE.sha256`): the association record (ordered finite
   package and generator maps, sibling-tail embeddings, coherence fields; no field that is a conclusion in disguise); the
   readout `S(T)` as a `CantorTreeCode` with its finite-prefix law; the joint meeting contract exporting ONE tuple
   `(S, θ, B, g, r, collar)` consumed by BOTH `actualAlphaDesignQuotientTarget` and `actualBetaCommonQuotientTarget` (compile the
   two instantiations: the frozen α and β statements must accept exactly this tuple); the geometric producer of the record
   from a source placement as a named UNPROVED statement.
3. A non-vacuity instance of the association record (the simplest honest tree; compile it) and the compiled check that the
   repeated-tree witness of the α package is NOT an instance unless the tree really is uniform.
4. Throwing audit (now required in every gate: an explicit walk of the constant closure of every delivered root that throws
   on an unknown constant; `collectAxioms` alone skips unknown constants), `REPORT.md`, `HANDOFF.md`.
Final message: status, official exit codes, `HANDOFF.md` path.
