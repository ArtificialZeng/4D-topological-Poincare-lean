# Task W2-A10 — helper lane (Antigravity CLI) — independent attack of the adopted top-level statements

Read `coord_lead/RULES.md` first and follow it exactly; then read `coord_lead/W2/INTERFACE_NOTES.md` in full (the entries
marked LEAD are binding decisions; decision 7 explains the helper lanes). You are a HELPER of the Codex lane (none: you report to the lead):
that lane owns the acceptance of its obligation; you take ONE named piece off its list and prove it completely.
Work until your target is proved; do not stop at a plan, a survey or a new packaging layer. Hours of work are expected.

Extra rules for helper lanes:
- Write ONLY new files whose names contain `_A10_` (for example `Poincare4DModern/Final/Attack_A10_<Topic>.lean`),
  your acceptance file `Poincare4DModern/Accept/A10.lean`, and `coord_lead/W2/A10/`. Never edit a file of another
  lane; import what you need. If you need a change elsewhere, write the request in `coord_lead/W2/INTERFACE_NOTES.md`.
- Builds: one at a time, single target (RULES §4). Sixteen workers share 16 cores: before each build run
  `ps -axo comm | grep -c -E '/lean$'`; if it prints more than 10, wait two minutes and check again.
- If the parent lane proves or replaces your target while you work (check its `coord_lead/W2/(none: you report to the lead)/REPORT.md` first
  line and INTERFACE_NOTES at every milestone), switch to the replacement or stop and say so.
- If your target is FALSE or unprovable as typed: prove that (compiled obstruction or precise argument), publish it in
  INTERFACE_NOTES at once, propose the corrected statement, and prove the corrected statement (decision 4).
- Finish with `coord_lead/W2/A10/REPORT.md`: first line `STATUS: CLOSED` or `STATUS: REDUCED (k residuals: names)` or
  `STATUS: REFUTED`, then the exact statements, the `#print axioms` output, files, build commands and results.

## Target
Today four lanes found false statements among the frozen interfaces within an hour (see INTERFACE_NOTES). Your job is
to ATTACK what is adopted NOW, before more is built on it. Statements: (i) `TwoScaleGenuineSmoothCInfDETStatement`
(`Core/TwoScaleDETInterface4D.lean:650`) — is it a true theorem of controlled smooth-input disc embedding (BKKPR
Thm 11.? / Freedman–Quinn Thm 5.x with control), or does some clause make it false or unprovable (inputs too weak,
outputs demanding properties of an existential witness, scale quantifiers in the wrong order, vacuous inputs)?
(ii) `BKKPR20Step1BObligation5D_v2`, `BKKPR20Step2Obligation5D_v2`, `BKKPR20Step3Obligation5D_preparedNecks` and the
consumer `cappedCylinder_product_of_active_BKKPR20_preparedNecks_pipeline_v2_5d`
(`Outer/BKKPR20_ActiveEndToEndBridgeV2_5D.lean`): is each obligation satisfiable for the real capped cylinder, and
does the consumer use the DET statement non-vacuously? (iii) the six headline theorems of Layer 1
(`Decomposition/`: `ball_to_ball_theorem`, `null_recursivelyStarlikeEquiv_shrinks`, `starlike_null_theorem_handle`,
`mixedRamifiedBW_shrinks_of_not_summable`, the Bing shrinking criterion, upper semicontinuity): do their statements say
what the books say, or are they weakened? For each finding: a compiled obstruction theorem where possible (new files
`Poincare4DModern/Final/Attack_A10_*.lean`), otherwise a precise argument with page references; verdict per statement
SURVIVES / DEFECT (with the repair you propose). Publish every DEFECT in INTERFACE_NOTES at once. No acceptance file;
REPORT first line `STATUS: ATTACK DONE (n defects)`. Do not repair other lanes' files.
