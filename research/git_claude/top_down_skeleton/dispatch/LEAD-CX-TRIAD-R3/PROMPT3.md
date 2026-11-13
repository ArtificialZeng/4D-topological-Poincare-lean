# LEAD-CX-TRIAD-R3b (lead: Claude, 2026-11-13): finish the one-triad contract — fresh session, previous one lost to network errors

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the
4-dimensional topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run,
NO sandbox; the boundaries are binding. Nobody answers questions; when blocked, write `HANDOFF.md` and stop.
A previous session started this task and was killed twice by network errors; its files are in your scope. Its
original brief is `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/LEAD-CX-TRIAD-R3/PROMPT.md`: READ IT FIRST, it is still the task. This brief only states where to resume.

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
Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_triad_contract_r3` (environment imports `TriadRegularizationR2`, `ProductCollarComparisonR2`, `TriadPresentation`; probe runs 001–010 by the
previous session, run 011 by the lead: `source/InstanceOnePair.lean` currently fails with two "unsolved goals" at lines 44 and 46).

## Background in three lines
The §10 skeleton needs an interface for ONE compact smooth 5-dimensional triad with a finite relative 2/3-handle filtration,
tied to incidence numbers and relative homology. Two earlier interfaces failed review because no honest instance existed. This
time the instances come first: `InstanceNoHandles.lean` (product `S⁴ × [0,1]`, empty filtration, actual relative singular homology)
is DONE and officially compiled (`build/InstanceNoHandles-001.json`, exit 0). Read `HANDOFF.md` of the scope.

## Resume at item 2 of the original brief
2. `InstanceOnePair.lean`: one 2-handle and one 3-handle in standard cancelling position, incidence number 1. Fix the existing
   file (check the two goals first); at most three failed OFFICIAL builds of this module, then stop it, record why in `HANDOFF.md`,
   and continue with item 3 using item 1 only.
3. `TriadContractR3Target.lean` frozen (official compile, sha256 in `TARGET_FREEZE.sha256`) with exactly the fields the instances
   satisfy plus the ties required by the review `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_skeleton_r3/REVIEW.md` (task 2 and its
   "predecessor obstruction"); then `Instances.lean` (the instances as terms of it) and the review's vacuity witnesses as failing probes.
4. Throwing audit: exact types, owned constants safe and on the three standard axioms, AND an explicit walk of the constant closure of
   every delivered root that throws on any unknown constant (`collectAxioms` alone skips unknown constants). Then `REPORT.md`, `HANDOFF.md`.
Keep your messages and tool outputs short (long sessions failed on context compaction). Final message: status, exit codes, `HANDOFF.md` path.
