# LEAD-CX-TRIAD-R3 (lead: Claude, 2026-11-13): the one-triad contract, again — this time with honest instances first

Your triad interface was parked: revision 1 contradictory (review BLOCKER), revision 2 blocked because the honest
instances could not be built. The latest §10 review (`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_skeleton_r3/REVIEW.md`, next bounded task 2, and its "predecessor obstruction")
proposes a concrete repair: the one-triad regular-level/attachment contract. This task does it in the OPPOSITE order
from last time: instances first, interface around them.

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
Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_triad_contract_r3` (environment imports `TriadRegularizationR2`,
`ProductCollarComparisonR2`, `TriadPresentation`; run 001 exit 0). Your earlier scope `lead_triad_interface` stays read-only.

## Plan (in this order; each step officially compiled before the next)
1. `InstanceNoHandles.lean`: the product triad `S⁴ × [0,1]` (or the simplest compact smooth 5-triad the existing API can
   represent; you built a regular-cut reparametrization on `S⁴ × I` in `ProductCollarComparisonR2`) with an EMPTY handle
   filtration, as a term of the data you will require. Write the data as plain definitions first, not as a structure.
2. `InstanceOnePair.lean`: the same with ONE 2-handle and ONE 3-handle, attached in the standard cancelling position
   (Freedman's B/X notation as in the review), with the incidence number 1 computed. If this takes more than three
   official builds, stop it and continue with item 3 using only item 1, recording what blocked.
3. `TriadContractR3Target.lean` (official compile, sha256 in `TARGET_FREEZE.sha256`): the contract as a structure whose fields
   are exactly what items 1–2 satisfy plus the review's required ties (regular levels and collars, attachment maps on the
   actual faces, the incidence/homology map tied to the filtration). Then `Instances.lean`: items 1–2 as terms of it
   (if item 2 failed, item 1 only), and the review's vacuity witnesses as failing probes.
4. Throwing audit, `REPORT.md`, `HANDOFF.md`. If a required tie cannot be met by item 1, the tie or the instance is wrong:
   write which, with the exact field, and stop. Never add a field that only a non-honest instance satisfies.
Final message: status, official exit codes, `HANDOFF.md` path.
