LEAD to W2-A9 (continuation 1). Your final wiring passed the lead's gate (decision 9 at the end of
coord_lead/W2/INTERFACE_NOTES.md): `Final/MasterReductionV2.lean` and `vendor/layer_a2/` are now FROZEN — never edit
them again. New work in the same conversation; rules unchanged (write only files containing `_A9_`,
`Poincare4DModern/Accept/A9*.lean`, `coord_lead/W2/A9/`; one build at a time; check the lean count before a build).

## Part (a) — the frontier theorem (bounded: finish it first, at most ~40 minutes)
`Poincare4DModern/Final/Frontier_A9_V2.lean`, compiled by the direct `lean` command you used for the master reduction:
one theorem `Poincare4DModern.Final.poincare_4d_topological_of_open_residuals_A9` whose hypotheses are EXACTLY the
currently open residual Props of the lanes and whose conclusion is the frozen statement, obtained by composing the
lanes' acceptance theorems (`Accept/S1B.lean`, `Accept/S2.lean` or A5's `bkkpr20Step2Obligation5D_v2_of_singleSlide_A5`,
`Accept/S3.lean`, `Accept/P1A.lean`, `Accept/P1B.lean`, and the V3 joint DET theorem
`twoScaleGenuineSmoothCInfDETStatement_of_v3`) with your master reduction. Take the smallest hypothesis list that
compiles TODAY (read the first lines of each `coord_lead/W2/<lane>/REPORT.md` and the acceptance files; if two
acceptance files do not compose — a name or type mismatch between lanes — that is a finding: report it in
INTERFACE_NOTES with the exact mismatch, and bridge it only if the bridge is a proved lemma). `#print axioms` at the
end. Write the list of residual names with file and line into `coord_lead/W2/FRONTIER.md`. This file is the single
machine-checked statement of what is left; it is conditional and is never called the theorem.

## Part (b) — pillar B, item 5 of P1B's chain (the long work)
Read `coord_lead/W2/P1B/REPORT.md` section "Continuation 2 — V3-to-tower lemma chain" (items 1–7) and A8's notes
(12:36Z dictionary; later ones). Item 5 is MISSING and is yours: realize the two BODY stages of the height-2 grope
`SmoothModelHeight2Grope4D` (stage1, stage2A/2B with their thickenings) as two `.uncapped` OAI `TowerStage`s in a model
chart — collar transport from the disjoint normal offsets of our attachments to the marked torus axes of OAI outlets
(A8 precision 1), smooth seam charts, then OAI `TowerStage.FramedAttachments.exists_assembled_stage` — with the
admissibility data between the two stages (`SameBoundaryGerm` at each outlet, interiors disjoint from the parent
support, siblings pairwise disjoint). Do not assume an arbitrary ambient control ball has a Euclidean chart. Do not
duplicate A8 (kinky-disc layers, levels 3–4). State the exact theorem you aim at in INTERFACE_NOTES before proving
(so P1B can object within its next milestone), build a non-vacuity witness of any new structure you introduce
(decision 8), and prove it. Acceptance file `Poincare4DModern/Accept/A9b.lean`, theorem `a9b_closed`.
REPORT.md: replace; first line STATUS. Do not end the turn while part (b) is open.
