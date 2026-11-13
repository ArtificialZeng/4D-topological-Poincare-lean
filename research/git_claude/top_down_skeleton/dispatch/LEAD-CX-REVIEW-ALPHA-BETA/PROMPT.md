# LEAD-CX-REVIEW-ALPHA-BETA (lead: Claude, 2026-11-13): joint independent review of the actual α and β designs

You are an INDEPENDENT REVIEWER (you reviewed the triad interface and skeleton revisions 2 and 3). Two other sessions
wrote, in parallel, the two halves of Freedman's recognition step for a Casson handle (Theorem 1.1): the α side on
the standard handle and the β side on the compactified Casson handle, which must meet in ONE common quotient. Do not
edit the reviewed files; do not prove their targets (necessary conditions and counterexample attempts are wanted).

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
Scope (scratch and report only): `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_alpha_beta`. It has TWO environments, because
the two halves live in incompatible Mathlib overlays (an environment-unification task is running separately):
- `.` (actual side): `dev/probe/Imp.lean` imports `ActualBetaCommonQuotientTarget`, `ActualBetaRecognitionTarget` (exit 0);
- `ideal_side/` (ideal side): its own `dev/probe/run.py` and `dev/probe/Imp.lean` import `ActualAlphaDesignQuotientTarget`,
  `ActualAlphaRecognitionTarget`, `ActualAlphaTreeTarget` (exit 0). Run probes from inside `ideal_side/` for that side.

## Reviewed packages
- α: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_actual_alpha_design` (`SPEC.md`, `PROOF_DAG.md`, `HANDOFF.md`, three frozen targets,
  `ActualAlphaSanity.lean`). Status: PARTIAL — the geometric association of a tree `T` with a design code `S(T)` is undefined.
- β: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_beta_design` (`SPEC.md`, `PROOF_DAG.md`, `HANDOFF.md`, three frozen targets,
  `ActualBetaDecomposition.lean` with six sanity lemmas).
Check both `TARGET_FREEZE.sha256` first and at the end. Background: the threading review's chain of 13 links
(`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_review_threading/REVIEW.md` section (d)), the collar endpoint `CommonQuotientTarget`
(`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_collar_endpoint`), the proved ideal Theorem 8.1 (`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_theorem81_final`),
Freedman 1982 (`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`).

## Questions (mark every claim COMPILED, in which of the two environments, or ARGUED)
1. Do the two halves meet: the same design data (`S`, `theta`, `Phi`, `Y`), the same meeting equation (α states
   `r(B.q(g z)) = designToY(z)`; find β's), the same collar marking? List every mismatch of objects, quantifiers or
   directions, with file and line, and the single statement that would make them meet.
2. The association `T ↦ S(T)`: α says it is undefined and belongs to the actual side; does β define or need it? Give the
   exact statement of the missing association (inputs that exist, outputs both halves consume), and say who should own it.
3. Each frozen target on each side: true as stated? too strong / too weak / vacuous / circular? Try a degenerate instance.
4. Is `idealTheorem81_holds` enough for the α recognition once `S(T)` exists, or is a further step missing?
5. Verdict per frozen target and per package (PASS / PASS_WITH_SCOPE / MAJOR / BLOCKER), and the next three bounded tasks
   in order (statement to freeze, inputs that exist, size class S ≤ 300 / M ≤ 1500 / L / DESIGN-OPEN).
Deliver `REVIEW.md` (findings by severity with file, line and a concrete fix; scratch files with sha256 and exit codes).
Final message: the verdict table and the path of `REVIEW.md`.
