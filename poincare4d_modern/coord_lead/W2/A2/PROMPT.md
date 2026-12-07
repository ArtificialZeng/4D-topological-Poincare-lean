# Task W2-A2 — helper lane (Antigravity CLI) — Step 1B: trading index 1 for 3 and 4 for 2

Read `coord_lead/RULES.md` first and follow it exactly; then read `coord_lead/W2/INTERFACE_NOTES.md` in full (the entries
marked LEAD are binding decisions; decision 7 explains the helper lanes). You are a HELPER of the Codex lane S1B:
that lane owns the acceptance of its obligation; you take ONE named piece off its list and prove it completely.
Work until your target is proved; do not stop at a plan, a survey or a new packaging layer. Hours of work are expected.

Extra rules for helper lanes:
- Write ONLY new files whose names contain `_A2_` (for example `Poincare4DModern/Outer/BKKPR20_Step1_A2_<Topic>.lean`),
  your acceptance file `Poincare4DModern/Accept/A2.lean`, and `coord_lead/W2/A2/`. Never edit a file of another
  lane; import what you need. If you need a change elsewhere, write the request in `coord_lead/W2/INTERFACE_NOTES.md`.
- Builds: one at a time, single target (RULES §4). Sixteen workers share 16 cores: before each build run
  `ps -axo comm | grep -c -E '/lean$'`; if it prints more than 10, wait two minutes and check again.
- If the parent lane proves or replaces your target while you work (check its `coord_lead/W2/S1B/REPORT.md` first
  line and INTERFACE_NOTES at every milestone), switch to the replacement or stop and say so.
- If your target is FALSE or unprovable as typed: prove that (compiled obstruction or precise argument), publish it in
  INTERFACE_NOTES at once, propose the corrected statement, and prove the corrected statement (decision 4).
- Finish with `coord_lead/W2/A2/REPORT.md`: first line `STATUS: CLOSED` or `STATUS: REDUCED (k residuals: names)` or
  `STATUS: REFUTED`, then the exact statements, the `#print axioms` output, files, build commands and results.

## Target
`Poincare4DModern/Accept/A2.lean`: `theorem Poincare4DModern.Accept.a2_closed : Poincare4DModern.Outer.W2OneFourPlanHyp5D`
(definition: `Outer/BKKPR20_Step1_W2Reduction5D.lean:184`). From a bounded-spread Morse structure without index 0/5
points, with controlled end paths and vertical collars, produce a `W2SurgeryPlan5D` ending in a pure index-2/3
structure. Mathematics: BKKPR §20.1 (p. 284) and Freedman–Quinn §7.6–7.7: for each 1-handle an arc through it and a
complementary arc on the lower boundary, a controlled contraction giving an embedded disc on the level above the
2-handles, a 2/3 birth, cancellation of the old 1-handle with the new 2-handle; dually for 4-handles; all in a locally
finite, control-small family (the cobordism is a proper h-cobordism over a contractible base — use the controlled end
paths the hypothesis provides). Read `coord_lead/W2/S1B/REPORT.md`, section "Named residuals".
