# LEAD-CX-REVIEW-TRIAD-R3 (lead: Claude, 2026-11-13): independent review of the frozen one-triad contract R3 (size S)

You are Codex, an independent REVIEWER under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the
4-dimensional topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`.
Non-interactive run, NO sandbox; boundaries binding. Nobody answers questions; when blocked, write `HANDOFF.md` and stop.
Keep messages and tool outputs short. You did not write the reviewed package; judge it, do not repair it.

## Boundaries (no sandbox; binding)
- Write ONLY inside the scope named below. Everything else is read-only. No Git commands that change state, no installs, no
  environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 dev/probe/run.py dev/probe/X.lean` (scratch checks; every run is archived) and, for a final
  compiled check module, `python3 environment/build.py <Module>`. Do not edit `environment/`. Caps 240 s / 8 GiB.
- No `sorry`/`admit`/`sorryAx`/new axioms in any compiled check module. At most fifteen failed probes per check topic.
- Label every claim **COMPILED** (with run id) or **ARGUED**. Never call a conditional statement unconditional.

Scope: `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_review_triad_r3` (environment = the reviewed scope's environment
plus its objects; `TriadContractR3Target`, `Instances`, `InstanceOnePair` import, run 001 exit 0).

## Reviewed package
`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_triad_contract_r3` (accepted by the lead's gate `AcceptTriadR3` for its
proved statements only; commit `a5b342239` on `agent/codex-4`): `TriadContractR3Target.lean` (FROZEN, `TARGET_FREEZE.sha256`),
`Instances.lean` (`ProductInstance.noHandles`, `noHandles_boundary_zero`, `noHandles_nonempty`), `InstanceOnePair.lean`
(local incidence 1 in `S² × S²`), `REPORT.md`, `HANDOFF.md`. Previous review of revision 2 (its findings must be re-checked):
`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_triad_r2/REVIEW.md` (BLOCKER: the full interface admitted no
final 3-handle; foot/free-face corner simultaneously in the old layer and the upper face).
A cancelling 2/3-pair instance is being built right now against this frozen contract by another worker
(`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_triad_one_pair`); do not wait for it and do not read its work.

## Questions (answer each with a verdict PASS / PASS_WITH_SCOPE / MAJOR / BLOCKER and evidence)
1. Consistency with handles: can an honest cancelling 2/3-handle pair inhabit `OneTriad`? Find every field that a pair with a
   nonempty 3-handle must satisfy and decide whether some field is unsatisfiable (in particular re-check the revision-2 BLOCKER
   corner and `predecessor_transport`). Where you claim unsatisfiability, give a COMPILED derivation of `False` from the fields
   plus an existing label.
2. Non-vacuity and faithfulness: is the no-handle instance honest (actual characteristic attachments, actual singular homology, no
   field filled by a definitional shortcut that makes later uses vacuous)? Is `boundary` derived from the SAME filtration and homology
   (not a free field)?
3. Meaning: does the side-free scope (empty side boundary, no ambient `OriginalRealization` parameter) still serve its consumers in
   the §10 skeleton (`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_section10_skeleton/SKELETON_R3.md`, H2 and the
   exchanged-boundary target)? Name what a consumer would still need (ARGUED).
4. Integrity: the reviewed sources match their receipts and `TARGET_FREEZE.sha256`; no forbidden tokens; the audit covers every
   owned declaration (re-run nothing official of theirs; you may re-check with probes).
Deliverables: `REVIEW.md` (verdict table first, then findings with file:line and COMPILED/ARGUED labels, then a short list of
required changes if any), `HANDOFF.md` (status, probe runs and exits, sha256 of your files).
Final message: overall verdict, `HANDOFF.md` path.
