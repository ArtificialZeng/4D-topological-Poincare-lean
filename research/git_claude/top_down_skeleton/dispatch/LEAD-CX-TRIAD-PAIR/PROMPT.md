# LEAD-CX-TRIAD-PAIR (lead: Claude, 2026-11-13): the one-triad contract R3 — the cancelling-pair instance (size M–L)

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox; boundaries binding.
Nobody answers questions; when blocked, write `HANDOFF.md` and stop. Keep messages and tool outputs short.

## Boundaries (no sandbox; binding)
- Write ONLY inside the scope named below. Everything else on this machine is read-only. No Git commands that change
  state (add, commit, push, reset, clean, checkout, switch, stash, rebase, merge, worktree). No installs, no
  toolchain, environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official, receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe, no receipt; iterate there first). The environment of the
  scope is prepared and tested by the lead: `dev/probe/Imp.lean` passed (run 001, exit 0). Do not edit
  `environment/`. Caps 240 s / 8 GiB per module: split modules, never raise caps.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms. Accepted axioms:
  `propext`, `Classical.choice`, `Quot.sound`. Never change a frozen file of another scope.
- Three strikes: at most three failed OFFICIAL builds and fifteen failed probes per module; then stop that module,
  write the last error and your diagnosis into `HANDOFF.md`, and finish whatever does not depend on it.
- The original theorem `poincare_4d_topological` is INCOMPLETE and stays so. Report exactly what is proved.
- Keep `HANDOFF.md` current after every finished item (status, sha256 of every file you created, official receipts with exit codes).

Scope: `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_triad_one_pair`. Environment: the accepted triad R3 scope
(`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_triad_contract_r3`, gate `AcceptTriadR3`, commit `a5b342239` on
`agent/codex-4`) plus its objects; `TriadContractR3Target`, `Instances`, `InstanceOnePair` import (run 001 exit 0).

## Context (read first)
`lead_triad_contract_r3/REPORT.md` and `HANDOFF.md`: the side-free contract `OneTriad A B X L U` is FROZEN (`TriadContractR3Target.lean`,
`TARGET_FREEZE.sha256`; never edit it) and instantiated by the no-handle product (`ProductInstance.noHandles`, boundary 0).
`InstanceOnePair.lean` proves only the middle-level calculation: factor spheres `(s,p)`, `(p,s)` in `S² × S²` meet once with
oriented incidence 1. The report's "Item 2 residual obligations" lists exactly what a cancelling-pair term needs: an initial product
stage, the 2-handle quotient with outgoing middle `S² × S²`, the 3-handle quotient, their face and smoothness proofs, regular-cut
collars/transports, and characteristic singular-homology bases identifying the connecting map with coefficient 1. Reuse the no-handle
instance's techniques and lemmas (product collars, lower-fixed transports, deformation retraction for the vanishing lower groups).

## The task
Construct `OnePair.triad : OneTriad A B X L U` (name binding) for ONE cancelling 2-handle/3-handle pair on `Sphere4 × [0,1]` (or the
standard cancelling-pair cobordism you choose: state it in `PLAN.md` with explicit formulas for both attaching maps), and prove
`OnePair.triad_boundary : OnePair.triad.boundary = <the 1×1 matrix/coefficient 1 in the contract's type>` from the SAME filtration.
1. `PLAN.md` first: the explicit spaces A B X L U, the two handle attaching maps (formulas), the regular cuts, and for EVERY field of
   `OneTriad` and of its sub-structures, one line saying how it is supplied (existing lemma name, or new lemma with its statement).
   If a field cannot be satisfied by any honest cancelling pair, STOP construction work, prove or exhibit why in a compiled probe
   (archived), and report it as a contract defect with the exact field — do not change the contract.
2. Build in small modules (attaching data; quotients and faces; smoothness; collars/transports; homology bases; assembly), each
   officially compiled before the next, `HANDOFF.md` after each.
3. Throwing audit (exact types of `OnePair.triad` and `OnePair.triad_boundary`; owned constants safe and std3; explicit constant-closure
   walk throwing on unknown constants), `REPORT.md`, `HANDOFF.md`. Do not end before the audit passes unless a strike rule applies or
   you state a concrete obstruction.
Final message: status, official exit codes, `HANDOFF.md` path.
