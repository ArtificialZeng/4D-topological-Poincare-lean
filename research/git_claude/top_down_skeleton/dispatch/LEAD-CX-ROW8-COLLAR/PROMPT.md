# LEAD-CX-ROW8-COLLAR (lead: Claude, 2026-11-13): row 8 of Theorem 5.1 — the local admissible collar (size S–M)

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox; boundaries binding.
Nobody answers questions; when blocked, write `HANDOFF.md` and stop. Keep messages and tool outputs short.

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
Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row8_local_collar` (environment imports `PlacementProjectionR3`, `PlacementSanityR3`, `CollarEndpoint`; run 001 exit 0).

## Context
Placement contract revision 3 (`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r3`, `SPEC.md`, `DECOMPOSITION_R3.md`, row 8) and its
independent review (`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_review_placement_r3/REVIEW.md`, section 5, row 8): "With a supplied rounded root-chart configuration, construct the boundary-admissible collar
and prove same-source containment/lift equations. Size S–M. Full assembly depends on rows 5–7." Revision 3 restricts collars to an
ADMISSIBLE class including the no-extra-boundary-contact condition (`lift_boundary_condition` of the revision-2 review); its existence is a
separate frozen statement (find it in `ControlledSBPlacementTargetR3.lean`). The collar endpoint consumes the result
(`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_collar_endpoint`: full vs shrunk collar, `RelativeCollarNormalization`).

## Deliverables
1. `PLAN.md`: the exact local statement — inputs: one supplied rounded root-chart configuration (as a structure of explicit data, no field
   that is the conclusion); outputs: an admissible collar in revision 3's class, its containment in the same source, the lift equations.
2. `LocalCollarTarget.lean` frozen (official compile, sha256 in `TARGET_FREEZE.sha256`); an honest instance of the input structure (the
   standard model chart) compiled; then the proof, module by module, each officially compiled before the next; `HANDOFF.md` after each.
3. Throwing audit (exact types; owned constants safe and std3; explicit constant-closure walk of every root throwing on unknown
   constants), `REPORT.md`, `HANDOFF.md`. Do not end before the audit passes unless a strike rule applies or you state a concrete obstruction.
Final message: status, official exit codes, `HANDOFF.md` path.
