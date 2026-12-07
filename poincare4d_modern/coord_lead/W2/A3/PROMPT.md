# Task W2-A3 — helper lane (Antigravity CLI) — DET pillar A: Stage 4 tubing on prepared outputs

Read `coord_lead/RULES.md` first and follow it exactly; then read `coord_lead/W2/INTERFACE_NOTES.md` in full (the entries
marked LEAD are binding decisions; decision 7 explains the helper lanes). You are a HELPER of the Codex lane P1A:
that lane owns the acceptance of its obligation; you take ONE named piece off its list and prove it completely.
Work until your target is proved; do not stop at a plan, a survey or a new packaging layer. Hours of work are expected.

Extra rules for helper lanes:
- Write ONLY new files whose names contain `_A3_` (for example `Poincare4DModern/Core/BKKPR15_16_A3_<Topic>.lean`),
  your acceptance file `Poincare4DModern/Accept/A3.lean`, and `coord_lead/W2/A3/`. Never edit a file of another
  lane; import what you need. If you need a change elsewhere, write the request in `coord_lead/W2/INTERFACE_NOTES.md`.
- Builds: one at a time, single target (RULES §4). Sixteen workers share 16 cores: before each build run
  `ps -axo comm | grep -c -E '/lean$'`; if it prints more than 10, wait two minutes and check again.
- If the parent lane proves or replaces your target while you work (check its `coord_lead/W2/P1A/REPORT.md` first
  line and INTERFACE_NOTES at every milestone), switch to the replacement or stop and say so.
- If your target is FALSE or unprovable as typed: prove that (compiled obstruction or precise argument), publish it in
  INTERFACE_NOTES at once, propose the corrected statement, and prove the corrected statement (decision 4).
- Finish with `coord_lead/W2/A3/REPORT.md`: first line `STATUS: CLOSED` or `STATUS: REDUCED (k residuals: names)` or
  `STATUS: REFUTED`, then the exact statements, the `#print axioms` output, files, build commands and results.

## Target
`Poincare4DModern/Accept/A3.lean`: `theorem Poincare4DModern.Accept.a3_closed : Poincare4DModern.Core.P1AStage4TubingAttachments_prepared`
(definition: `Core/BKKPR15_16Stage4PreparedReduction4D.lean:378`; use the namespace as declared). Mathematics: BKKPR
Prop. 16.2 (pp. 231–234): from the prepared Stage 3 output (smooth Whitney discs with smooth outer collars, inner
match, genuine Clifford/meridional transverse geometry) build the punctured smooth tubing that turns each disc into a
height-2 model grope with the nine output clauses of `hP1A_v2`. Note decision 5 (interface V3 will ADD transverse
data to the output; follow INTERFACE_NOTES — if the P1A lane re-defines this residual for V3, target the new one).
