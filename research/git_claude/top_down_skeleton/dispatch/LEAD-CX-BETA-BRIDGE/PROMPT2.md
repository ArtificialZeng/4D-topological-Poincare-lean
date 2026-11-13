# LEAD-CX-BETA-BRIDGE (lead: Claude, 2026-11-13, relaunch in a fresh session): one β bridge — sphere shrinking to relative majorant approximation

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional topological Poincaré conjecture. Non-interactive run, NO sandbox; boundaries binding. A first session of this task died on network errors before writing any file; its last finding is recorded below under "Known obstacle". Keep messages and tool outputs short.

Another session proved the Ambient localization with source majorants and the majorant transport and collar gluing of the handle
model (`lead_ideal_whole_model_proofs`, `lead_handle_majorant_gluing`). The β side of the recognition step now needs the same
calculus. The joint review of the α and β designs (`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_alpha_beta/REVIEW.md`, next bounded task 3) asks: "Freeze and attack one β
sphere-to-relative-majorant bridge (M ≤ 1500 for the generic conditional bridge; actual gap geometry remains L). Inputs: the
explicit β relation and sphere quotient, `betaSphereControlTarget`, the source/target compactification APIs, imported relative
sphere shrinking, proper-map tools and `RelativeMajorantApproximation`. State the commuting interior/one-point comparison,
properness and closed regular collar conditions explicitly. Derive arbitrary positive source-majorant approximation after
removing infinity and splicing on that same collar."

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
Scope: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_beta_sphere_bridge` (environment = the β design environment with its objects;
`dev/probe/Imp.lean` imports `ActualBetaRecognitionTarget`, `ActualBetaCommonQuotientTarget`, `ActualBetaDecomposition`; run 001
exit 0). The β design files (`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_beta_design`) are read-only: read its `SPEC.md`, `PROOF_DAG.md`
(steps B0–B11) and the frozen targets first.

## Known obstacle (from the first session)
The available punctured-sphere theorem keeps CONSTANT errors in the sphere metric, while the β conclusion needs arbitrary positive source majorants that may vanish at infinity. So the bridge must convert constant-error sphere approximations into majorant approximations on the complement of the point at infinity: choose, for a given majorant, a sequence of sphere approximations with errors decreasing on an exhaustion by compact sets, and splice them on the closed regular collar (the same splicing pattern as the majorant gluing of the handle model: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_handle_majorant_gluing`, read-only). If that is false in the stated generality, say exactly which extra hypothesis (for example properness, local compactness, a regular collar at infinity) makes it true, and freeze the statement with it.

## Deliverables (in order)
1. `BRIDGE.md`: the exact conditional statement (generic: any compact metric source with a one-point compactification, a
   decomposition whose sphere quotient is approximable relative to a closed regular collar, the interior/one-point comparison
   commuting) and which step(s) B0–B11 of the β DAG it closes.
2. `BetaSphereBridgeTarget.lean`: freeze it (official compile, sha256 in `TARGET_FREEZE.sha256`), then prove it, modules
   officially compiled one after another; reuse your majorant lemmas by copying the needed statements into your own modules
   under new names if the ideal-side modules cannot be imported here (they are in another Mathlib overlay).
3. Throwing audit (exact type; owned constants safe and std3; an explicit walk of the constant closure of every delivered
   root that throws on any unknown constant, because `collectAxioms` alone skips unknown constants), `REPORT.md`, `HANDOFF.md`.
Do not end before the audit passes unless a strike rule applies or you state a concrete obstruction. Final message: status,
exit codes, `HANDOFF.md` path.
