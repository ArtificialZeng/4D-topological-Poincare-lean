# LEAD-CX-TRIAD-PAIR4 (lead: Claude, 2026-11-13): the cancelling 2/3-pair instance of the corner-relaxed triad contract R4 (size M–L)

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox; boundaries binding.
Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (no sandbox; binding)
- Write ONLY inside the scope named below. Everything else on this machine is read-only. No Git commands that change
  state, no installs, no toolchain, environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official, receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe; iterate there first). Environment prepared and tested by the lead:
  `dev/probe/Imp.lean` imports `TriadContractR4Target`, `Instances4`, `CornerSanity4`, `InstanceOnePair`, `CornerModel` (run 001 exit 0).
  Do not edit `environment/`. Caps 240 s / 8 GiB per module: split modules. Prefix every module name with `Pair4` (a module named like an
  existing library module shadows it and blows the memory cap).
- HARD OUTPUT CAP: no tool output above 8 KB. Never `cat` a whole Lean or Mathlib file; use `grep -n` and `sed -n 'a,bp'` with at most
  60 lines; pipe logs through `tail -20`. (Two sessions died today with "Bad Request" after 100–140 KB outputs.)
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`,
  `Classical.choice`, `Quot.sound`. Never change a frozen file of another scope.
- Three strikes: three failed OFFICIAL builds and fifteen failed probes per module; then stop that module, record the last error and
  your diagnosis in `HANDOFF.md`, and finish whatever does not depend on it.
- The original theorem `poincare_4d_topological` is INCOMPLETE. Report exactly what is proved.
- Keep `HANDOFF.md` current after every finished module (status, sha256 of created files, receipts with exit codes).

Scope: `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_triad_one_pair4`.

## Inputs (read first, with the output cap)
- The frozen corner-relaxed contract `OneTriad4` (`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_triad_contract_r4`,
  `PLAN.md` = field-by-field diff from R3, `source/TriadContractR4Target.lean`, `Instances4.lean` with `noHandles4`). Accepted by the lead's
  gate `AcceptTriadR4` (commit `684b53d49` on `agent/codex-3`).
- Your previous attempt against R3: `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_triad_one_pair/PLAN.md` (explicit spaces
  A B X L U, both attaching formulas, a supply line for every field) and `REPORT.md` (the corner obstruction, now excluded by R4's
  `Corner k = Foot k ∩ FreeFace k` relaxation). Reuse that plan; change only what R4 changed.
- `InstanceOnePair.lean` (factor spheres in `S² × S²`, local oriented incidence 1) and the no-handle instance's techniques (product
  collars, lower-fixed transports, deformation retraction for vanishing lower groups).

## The task
Construct `OnePair4.triad : OneTriad4 A B X L U` (name binding) for ONE cancelling 2-handle/3-handle pair as planned, and prove
`OnePair4.triad_boundary : OnePair4.triad.boundary = <coefficient ±1 in the contract's type>` from the SAME filtration and homology.
1. `PLAN.md` (update of the earlier plan): every `OneTriad4` field and subfield with its supply line; mark the fields R4 changed.
   If some field still cannot be satisfied by the honest pair, STOP construction, compile a probe showing the exact clash (archived),
   and report it as a contract defect with the exact field — do not change the contract.
2. Build in small modules (`Pair4Attach`, `Pair4Quotients`, `Pair4Faces`, `Pair4Smooth`, `Pair4Collars`, `Pair4Homology`, `Pair4Triad`),
   each officially compiled before the next; `HANDOFF.md` after each.
3. Throwing audit `Pair4Audit` (exact types of `OnePair4.triad` and `OnePair4.triad_boundary`; owned constants safe and std3; explicit
   constant-closure walk throwing on unknown constants), `REPORT.md`, `HANDOFF.md`.
Final message: status, official exit codes, `HANDOFF.md` path.
