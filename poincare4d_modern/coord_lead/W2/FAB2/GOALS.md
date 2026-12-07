# FAB2 — long-run goals (written 2026-12-05T14:47Z by the user's operator session)

This file SUPERSEDES the earlier "finish and stop" order. Do NOT stop. The user's decision:
the project `poincare4d_modern` is being paused for every other lane (Codex and Antigravity
lanes are winding down and will not be resumed for days), but FAB2 keeps running, alone and
UNSUPERVISED, for as long as it can. Nobody will answer questions, nobody gates your work
until a future restart. So you must leave a trail a stranger can trust.

## Standing rules (they replace supervision)

1. Truth first. The theorem is OPEN. Never write CLOSED for anything without a compiled Lean
   theorem whose `#print axioms` shows only `propext, Classical.choice, Quot.sound`.
   No `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `native_decide`. Never weaken
   or edit a statement you were asked to prove; if a statement is false as typed, prove a
   compiled refutation (`theorem ..._FAB2_refuted : ¬ ...`) and then state and prove a
   repaired statement in your own file, explaining the repair.
2. Write ONLY: files whose name contains `_FAB2_` or starts with `P1BFAB2`/`FAB2` under
   `Poincare4DModern/`, `Poincare4DModern/Accept/FAB2.lean`, and `coord_lead/W2/FAB2/`.
   Append-only entries to `coord_lead/W2/INTERFACE_NOTES.md` headed `### W2-FAB2 — <UTC> — ...`.
   Never edit, move or delete any other file (frozen files, other lanes' files, lakefile,
   .lake, vendor, git state). No git commands that change anything.
3. One build at a time. `PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.<Module>`;
   for files importing the vendored OAI library use `zsh coord_lead/W2/P1B/build-direct.sh <file.lean>`.
   Before a build: `ps -axo comm | grep -c -E '/lean$'`; wait if it is above 10.
4. No subagents, no workflows, no web, no other CLIs or models, no credentials.
5. Times: always from `date -u`. Never invent a time.
6. Trail: keep `coord_lead/W2/FAB2/HANDOVER.md` CURRENT — rewrite it at every milestone and at
   least every 30 minutes: per goal its status (OPEN / PROVED / REFUTED+REPAIRED / PARTIAL),
   every file with compile status, exact build command and last result, what is proved, what
   is NOT proved, the exact next step. Append one line per milestone to `PROGRESS.md`.
   Keep `REPORT.md` first line `STATUS: ...` strictly true.
7. If one goal gives no compiled progress for about 3 hours, record precisely where it is
   stuck in HANDOVER.md, move to the next goal, and come back later. Prefer small compiled
   lemmas that a later prover can use over large uncompiled files. Read the other lanes'
   `coord_lead/W2/<LANE>/HANDOVER.md` and `REPORT.md` before redoing anything; reuse their
   compiled declarations. The current list of open residuals is `coord_lead/W2/FRONTIER.md`.

## Goals, in order
G1. Finish the piece in hand: `Core/P1BFAB2_TowerAssembly4D.lean` compiling, with
    `P1BFAB2TowerAssemblyProp` and its implication to the adopted residual.
G2. Frontier residual 5: `Poincare4DModern.Core.P1BSeparatedGeometricTowerAssemblyV3`
    (`Core/OAISeparatedGeometricTowerAssemblyV3_4D.lean:20`) — the four-level tower and collar
    assembly from the separated balanced cap family; prove it, or refute and repair.
G3. Pillar B body: the two-level body implementation of `Accept/A9b.lean`; statement in
    INTERFACE_NOTES.md (A9, 13:40Z), compiled modules in `coord_lead/W2/A9/HANDOVER.md`.
G4. Frontier residual 4: `Poincare4DModern.Core.P1BHeight2CoreCapSeparationV3`
    (`Core/OAIV3BalancedCapSeparation4D.lean:134`), together with P1C's remaining
    `P1CSelectedCrossingMeridianFills`; read LEAD decision 15 (second-layer separation cannot be
    done in the intrinsic tower neighbourhood) and `coord_lead/W2/P1C/REPORT.md`, `A8/HANDOVER.md`.
G5. `theorem fab2_closed : Poincare4DModern.Core.hP1B_v3` in `Accept/FAB2.lean`, from G2 and G4
    through `Poincare4DModern.Accept.p1b_closed` — only when both are really proved.
