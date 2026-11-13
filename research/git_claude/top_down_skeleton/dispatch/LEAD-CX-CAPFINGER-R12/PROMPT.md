# LEAD-CX-CAPFINGER-R12 (lead: Claude, 2026-11-13): cap finger residuals R1 and R2 (size M)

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
- The original theorem `poincare_4d_topological` is INCOMPLETE and stays so. Report exactly what is proved; a
  conditional statement is never reported as unconditional.
- Keep `HANDOFF.md` current after every finished item (status DONE / PARTIAL / BLOCKED, sha256 of every file you
  created, official receipts with exit codes, failed-build counts), so an interrupted run is usable.

Scope: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_cap_finger_r12`. Its environment is the environment of the
accepted joint-data scope plus that scope's objects, so `JointDataIteration`, `ThickenedPreparationCore`, `ProtectedMidpointCore`,
`GPDimensionObstruction` and everything they import are importable (run 001 exit 0).

## Context (read these first, in this order; do not read the whole library)
1. `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_cap_finger_joint_data/REPORT.md` and `SUPPLIERS.md`
   (accepted by the lead's gate `AcceptCapFingerJointData`, commit `f86f03bb8` on `agent/codex-desk`).
2. Its sources `OriginalJointDataTarget.lean`, `JointPreparationTarget.lean`, `JointMixedTarget.lean`, `ThickenedPreparationTarget.lean`,
   `JointDataIteration.lean` (all frozen: never edit them; you only import them).
3. The suppliers named in `SUPPLIERS.md` with their modules (the expanded residual ledger with index `Option (Sum cutIndex cutIndex)`,
   the whitney joint framed family with `jointFramedPairOutput`, the initial state assembly `initialStateAssemblyTarget_holds`).

State: the original joint data target is proved CONDITIONALLY on two residual hypotheses:
- R1 `originalPairPreparationTarget` (for every original T/hT/w a `PairPreparation` on the SAME F/g); the obstruction recorded there is
  that the chain gives everything "for every existing residual label k" but nothing supplies a k when the residual index is empty;
- R2 `originalSelectedMixedPacket hPrep` (the five-field `initialMixedPacket` at the literal disk `d = lowerTwistActualDisk D.β C.Ψ C.δ C.m`);
  `jointFramedPairOutput` supplies the five fields only for its NEW relative replacement β with `EqOn β d` outside `closure O`.

## Lead decisions (binding)
D1 (R1 is split by cases, NOT weakened). The cap finger iteration removes one mixed lens–cap pair per round. If the residual index
is EMPTY there is nothing to remove. Item 1 below proves the frozen conclusion in that case WITHOUT a pair preparation, and proves
R1 in the non-empty case from the existing chain.
D2 (R2 moves to the prepared lens β, by a REVISED frozen statement, only if the assembly accepts it). The literal-d packet is a general
position statement at a fixed disk and is not expected to be provable as stated. A revised target in which the initial lens is the
relative replacement β (with `EqOn β d` outside `closure O` retained as a clause, β produced by the SAME `jointFramedPairOutput` call on
the SAME selected D/C) is acceptable if and only if every consumer of the initial mixed packet (the initial state assembly and the
iteration) uses d only through the packet's fields. Item 2 decides this and FREEZES the revised statements; it proves NOTHING about
them (frozen targets are reviewed independently before any proof is compiled against them).

## Items (in order)
1. R1 by cases. In `PLAN.md` first write the exact case split you will use, with Lean names: (A) the residual index of the SAME
   expanded ledger read is empty; (B) some label k exists. Then:
   (A) Prove that the frozen original cap finger iteration conclusion (the conclusion of `originalCapFingerIteration_unconditional`,
   unchanged) holds for that T/hT/w under emptiness, with no pair-preparation hypothesis and no R2 hypothesis. If the frozen conclusion
   cannot hold with zero rounds (for example a field demands an existing pair), STOP item 1A, write into `REPORT.md` the exact clause
   and why, compile a small probe showing the clause, and continue with 1B. Do not change any frozen statement.
   (B) Prove `PairPreparation` on the SAME F/g from an existing k, via `thickenedPreparationTarget_holds` and the SAME retained
   repaired/thickened read and `selectedResidualWhiskerClause` supplied by the chain for that k. If the chain gives the read/whisker
   clause only under extra hypotheses, list them exactly (names, modules) and prove what follows from them.
   Deliverable theorem shapes (names binding, statements must quote the frozen definitions; no new definitions of the targets):
   `iteration_of_emptyResidual`, `pairPreparation_of_label`, and, if both succeed, `originalCapFingerIteration_of_R2 :
   (∀ T hT w, R2-at-selection) → <frozen iteration conclusion>` with R1 DISCHARGED. Each in its own module, officially compiled.
2. R2 decision and freeze. Read the initial state assembly source and list in `REPORT.md` every occurrence where the literal d (or
   `lowerTwistActualDisk`) is used other than through the five packet fields (file:line). Then:
   - if there is none: freeze `R2PreparedLensTarget.lean` with (a) `initialMixedPacketAt β` = the five frozen fields with d replaced by β,
     (b) `preparedLensTarget`: for every original selection (the SAME selected D/C of the joint data scope), ∃ β from
     `jointFramedPairOutput` on that D/C with `EqOn β d (closure O)ᶜ` and `initialMixedPacketAt β`, (c) `initialStateAssemblyR2Target`:
     the assembly statement with the initial lens β in place of d and otherwise unchanged. Official compile; sha256 into `TARGET_FREEZE.sha256`.
   - if there is such a use: do not freeze; report the uses and what a revised assembly would have to change.
   Do NOT prove (b) or (c) in this run.
3. Throwing audit module (exact types of the item-1 theorems; owned constants safe and on the three standard axioms; explicit
   constant-closure walk of every root that throws on an unknown constant — `collectAxioms` alone skips unknown constants),
   `REPORT.md`, `HANDOFF.md`.

Final message: status per item, official exit codes, `HANDOFF.md` path.
