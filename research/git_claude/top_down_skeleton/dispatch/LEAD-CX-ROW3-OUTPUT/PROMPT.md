# LEAD-CX-ROW3-OUTPUT (lead: Claude, 2026-11-13): Theorem 5.1 row 3 — generator caps of τ₂ (A6), the row-3 output (A7), then A3 (size M)

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox; boundaries binding.
Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (no sandbox; binding)
- Write ONLY inside the scope named below. Everything else on this machine is read-only. No Git commands that change
  state, no installs, no toolchain, environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official, receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe; iterate there first). Environment prepared and tested by the lead:
  `dev/probe/Imp.lean` imports `R34SpineConverse`, `R34LowSpinePi1`, `R34ZeroNegligible`, `TorusOff`, `R34Row3` (run 001 exit 0); the
  modules of `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_low_spine_complement_pi1` (e.g. `SourceMeridian`,
  `CollarInj`) are on the path. Do not edit `environment/`. Caps 240 s / 8 GiB per module. Prefix every module name with `Row3`.
- HARD OUTPUT CAP: no tool output above 8 KB. Never `cat` a whole Lean or Mathlib file; use `grep -n` and `sed -n 'a,bp'` with at most
  60 lines; pipe logs through `tail -20`.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`,
  `Classical.choice`, `Quot.sound`. Never change a frozen file of another scope.
- Three strikes per module: three failed OFFICIAL builds or fifteen failed probes; then stop that module, record the last error and
  your diagnosis in `HANDOFF.md`, and go on with what does not depend on it.
- The original theorem `poincare_4d_topological` is INCOMPLETE. Report exactly what is proved; conditional is never unconditional.

Scope: `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_rows34_row3`.

## Inputs
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_thm51_rows34`: `PROOF_DAG.md` rows A3, A6, A7; frozen `R34Row3.lean`
(`Row3Output`, `TorusCompression`, `row3OutputTarget`, namespace `Poincare4D.Thm51Rows34`). Accepted inputs you consume:
`torusOffTarget_holds` (module `TorusOff`), `secondMeridianFilling` (`R34Transfer`), `spine_pushforward`, `lowSpinePi1_of_noTerminal`
(this run's predecessor scope `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_rows34_leaves`), and
`sourceMeridianNullTarget_holds` (module `SourceMeridian`: every normal circle of a second-stage core is null). The independent
review (`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_rows34/REVIEW.md` §1) says the avoidance obstruction is
removed and only `compression` and `dualCap` remain for `Row3Output`, plus the filling-hypothesis gap of the universal target.
Status note from the lead: `row3OutputTarget` is kept as an AUXILIARY nullhomotopy-data target (a revision with the algebraic-dual output
is being frozen separately); proving it is still required.

## Items
1. A6 `Row3Caps.lean`: for every tree with `LowNonterminal T 2` (or, if the existing suppliers need it, `NoTerminalVertices T` — state
   which), both generators of the distinguished torus τ₂ bound disks in `T₃ − C₁₋₂`, in exactly the form of the `compression` and
   `dualCap` fields of `Row3Output`. Plan (PROOF_DAG A6): a homotopy in the plumbing chart (`KinkyPlumbing.closedRealization`
   coordinates) from a torus generator to a normal circle of one sheet, then `sourceMeridianNullTarget_holds` (or
   `secondMeridianFilling` plus a slide), transported through `spine_pushforward`/`compare`.
2. A7 `Row3Output.lean`: `row3OutputTarget_holds : row3OutputTarget` if A6 holds under `LowNonterminal T 2`; otherwise
   `row3Output_of_noTerminal : ∀ T, CoreCassonTarget.NoTerminalVertices T → Nonempty (Row3Output (carriedSpines T 2))` and an exact
   statement of the remaining gap.
3. A3 (only if time remains) `Row3LowNonterminal.lean`: remove `NoTerminalVertices` in favour of `LowNonterminal T 2` in A2 /
   `secondMeridianFilling` (PROOF_DAG A3: read where the hypothesis is used inside `MeridianDisk`/`SourceMeridian`, or prove a
   tree-extension lemma). If it needs more than one module of new geometry, stop and describe it.
4. Throwing audit `Row3Audit` (exact types; owned constants safe and std3; explicit constant-closure walk throwing on unknown
   constants), `REPORT.md`, `HANDOFF.md`.
Final message: status per item, official exit codes, `HANDOFF.md` path.
