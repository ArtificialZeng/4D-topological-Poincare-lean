# LEAD-CX-REQUEST-BRIDGE (lead: Claude, 2026-11-13): §10 — the N-indexed post-pass tower and request bridge

Your §10 skeleton revision 3 was independently reviewed: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_skeleton_r3/REVIEW.md` and the corrected map `…/lead_review_skeleton_r3/MAP.md`
(read both completely first). Verdict PASS_WITH_SCOPE. This task is the review's next bounded task 3 (and the
placement part of task 1), statements and elementary transport only.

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
Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_section10_request_bridge` (environment imports `Section10SkeletonR3` and
`ControlledSBPlacementTargetR2`; run 002 exit 0). The skeleton scope stays byte-identical (read-only).

## What to do
1. `SPEC.md`: from Freedman pp. 449–450 (F:3821–3874, source `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`)
   and finding 3 of the review: which passed D/A intersections the X Whitney towers pair after the handle passes; their
   Whitney framing; the request family `J` (finding 2: source/destination framed towers, relative height, field or
   local flow, protected sets and radii) and where each datum is produced (H3, the pass normalization N, or Morse data).
2. Frozen statement modules (official compile, sha256 in `TARGET_FREEZE.sha256`): an N-indexed version of the raw middle
   data and of the request family (the towers indexed by the passed configuration, so that a tower cannot be chosen
   before N exists — the review's compiled run005 must fail against the new types); the bridge statement from the
   N-indexed towers to the H4 request family; an alias module `PlacementAlias.lean` through which every placement type is
   imported, now pointing at revision 2, so that a later switch to revision 3 is a one-line change.
3. Proved: the elementary transport lemmas the review names (restriction, reindexing, the per-request diagram on one
   fixed source output), and the failing replay of run005 kept as a probe log.
4. Throwing audit, `REPORT.md`, `HANDOFF.md` (status, hashes, three points for a reviewer). No geometry is to be proved.
Final message: status, official exit codes, `HANDOFF.md` path.
