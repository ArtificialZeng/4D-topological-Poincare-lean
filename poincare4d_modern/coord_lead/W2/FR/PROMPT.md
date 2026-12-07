# Task W2-FR — keep the machine-checked frontier theorem current (engineering, no new mathematics)

Read `coord_lead/RULES.md` first and follow it exactly. Then read LEAD decisions 12 and 17 at the end of
`coord_lead/W2/INTERFACE_NOTES.md` and the file `coord_lead/W2/FRONTIER.md`.

## What exists
`Poincare4DModern/Final/Frontier_A9_V2.lean` (lane A9, state of 14:04Z, 7 residuals; do NOT edit it) composes the lane
acceptance theorems `Accept/DET` (= `Accept/P1A` + `Accept/P1B`), `Accept/S1B`, `Accept/S2`, `Accept/S3` with the frozen
`Final/MasterReductionV2.lean`. It is built by `coord_lead/W2/A9/build_frontier.sh` into the overlay
`coord_lead/W2/A9/.direct` (do not write there). Since 14:04Z the acceptance files changed:
`Accept/S1B.lean` now takes ONE hypothesis `W2PreparedLeveledTrade5D`; `Accept/P1A.lean` takes
`P1ACassonSequentialPendingHyp`, `P1AWhitneyCompletionHyp_piece`, `P1AStage4TorusAttachments_piece`;
`Accept/P1B.lean` takes `P1BHeight2CoreCapSeparationV3`, `P1BSeparatedGeometricTowerAssemblyV3`;
`Accept/S3.lean` takes `Step3SelectedA7RawNeckProducerResidual5D`; `Accept/S2.lean` takes none.
Read the files themselves: they are the truth, not this list.

## What to do
1. Write `Poincare4DModern/Final/Frontier_FR.lean` with ONE theorem
   `Poincare4DModern.Final.poincare_4d_topological_of_open_residuals_FR`: hypotheses = exactly the hypotheses of the
   CURRENT acceptance theorems (each a named Prop, no bundling, no new definitions), conclusion = character for
   character the conclusion of `Frontier_A9_V2.lean` (the frozen statement: universe-polymorphic `M`, `T2Space`,
   `ChartedSpace (EuclideanSpace ℝ (Fin 4)) M`, `h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1`,
   `Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)`). End the file with `#print axioms` of it.
2. Build it with your own copy of A9's script, `coord_lead/W2/FR/build_frontier.sh`, overlay `coord_lead/W2/FR/.direct`
   (same symlink method; never modify `.lake/`, `Poincare4DModern/Accept/.direct/`, `vendor/`). If an acceptance
   object is older than its source, rebuild THAT single target the way its lane does (main lib: single-target
   `lake build Poincare4DModern.Accept.<X>`; OAI-dependent: `coord_lead/W2/P1B/build-direct.sh <file>`), one build at a
   time; never a global build, never `lake clean`.
3. Rewrite `coord_lead/W2/FRONTIER.md`: time, the theorem verbatim, SHA-256 of the file, the table of residuals
   (owner lane, Prop name, definition file:line, which acceptance theorem it feeds), the `#print axioms` line, and a
   section "Changes since the previous frontier" listing each FRONTIER line of the notes it absorbed. Keep the
   sentence that the result is conditional and is not the theorem.
4. Append one note to INTERFACE_NOTES.md: "W2-FR — <time> — frontier rebuilt: N residuals" with the list.
5. Write `coord_lead/W2/FR/REPORT.md`: first line `STATUS: CLOSED (frontier of <time>, N residuals)`, the exact build
   command and full output.

## Write domain
`Poincare4DModern/Final/Frontier_FR.lean`, `coord_lead/W2/FR/`, `coord_lead/W2/FRONTIER.md`, one appended note.
Nothing else. Do not edit any acceptance file or any lane's source. If an acceptance file does not compile, do not
repair it: report which and stop.

## Acceptance
The lead recompiles the file in a scratch copy and walks the closure of the theorem (three standard axioms, no
sorryAx, hypotheses exactly the acceptance hypotheses).
