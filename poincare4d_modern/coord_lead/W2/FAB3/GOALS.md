# FAB3 — long-run goals (written 2026-12-05T14:47Z by the user's operator session)

This file SUPERSEDES the earlier "finish and stop" order. Do NOT stop. The user's decision:
the project `poincare4d_modern` is being paused for every other lane (Codex and Antigravity
lanes are winding down and will not be resumed for days), but FAB3 keeps running, alone and
UNSUPERVISED, for as long as it can. Nobody will answer questions, nobody gates your work
until a future restart. So you must leave a trail a stranger can trust.

## Standing rules (they replace supervision)

1. Truth first. The theorem is OPEN. Never write CLOSED for anything without a compiled Lean
   theorem whose `#print axioms` shows only `propext, Classical.choice, Quot.sound`.
   No `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `native_decide`. Never weaken
   or edit a statement you were asked to prove; if a statement is false as typed, prove a
   compiled refutation (`theorem ..._FAB3_refuted : ¬ ...`) and then state and prove a
   repaired statement in your own file, explaining the repair.
2. Write ONLY: files whose name contains `_FAB3_` or starts with `P1BFAB3`/`FAB3` under
   `Poincare4DModern/`, `Poincare4DModern/Accept/FAB3.lean`, and `coord_lead/W2/FAB3/`.
   Append-only entries to `coord_lead/W2/INTERFACE_NOTES.md` headed `### W2-FAB3 — <UTC> — ...`.
   Never edit, move or delete any other file (frozen files, other lanes' files, lakefile,
   .lake, vendor, git state). No git commands that change anything.
3. One build at a time. `PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.<Module>`;
   for files importing the vendored OAI library use `zsh coord_lead/W2/P1B/build-direct.sh <file.lean>`.
   Before a build: `ps -axo comm | grep -c -E '/lean$'`; wait if it is above 10.
4. No subagents, no workflows, no web, no other CLIs or models, no credentials.
5. Times: always from `date -u`. Never invent a time.
6. Trail: keep `coord_lead/W2/FAB3/HANDOVER.md` CURRENT — rewrite it at every milestone and at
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
G1. Finish the piece you claimed: `Step3SmoothNeckFamilyProducer_FAB3` (the smooth double-tube
    neck family on a prepared input at every DET scale), compiled, in a `_FAB3_` file.
G2. Frontier residual 7: `Poincare4DModern.Outer.Step3SelectedA7RawNeckProducerResidual5D`
    (`Outer/BKKPR20_Step3_SelectedA7RawNecks5D.lean:14`) — prove it, or refute and repair. Read
    `coord_lead/W2/S3/REPORT.md` (remaining geometry: regular G choice and generic paired shifts,
    endpoint chart orientation / tangent compatibility, chart assembly into the global family).
G3. Step 3 non-vacuity witness: `step3PreparedSmoothNeckWitness_nonvacuous` (brief
    `coord_lead/W2/A6/CONTINUE1.md`, state `coord_lead/W2/A6/HANDOVER.md`), in a `_FAB3_` file and
    `Accept/FAB3.lean`; do not edit A6's files.
G4. A7's uncompiled `Outer/BKKPR20_Step3_A7_CollarSystem5D.lean`: re-prove in `_FAB3_` files the
    theorems of it that G2 needs (`coord_lead/W2/A7/HANDOVER.md`).
G5. Frontier residual 6: `Poincare4DModern.Outer.W2PreparedLeveledTrade5D`
    (`Outer/BKKPR20_Step1_W2TradeLeveledStatement5D.lean:20`). Its predecessor was suspected FALSE
    (fixed-wall chamber obstruction, see `coord_lead/W2/S1B/REPORT.md`): first decide truth with a
    compiled proof or a compiled refutation, then repair if needed.
G6. `theorem fab3_closed : Poincare4DModern.Outer.BKKPR20Step3Obligation5D_preparedSmoothNecks`
    in `Accept/FAB3.lean` through `Poincare4DModern.Accept.step3_closed` — only when G2 is proved.
