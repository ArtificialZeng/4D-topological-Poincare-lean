# Task W2-A1 — helper lane (Antigravity CLI) — Step 1B: same-level rearrangement

Read `coord_lead/RULES.md` first and follow it exactly; then read `coord_lead/W2/INTERFACE_NOTES.md` in full (the entries
marked LEAD are binding decisions; decision 7 explains the helper lanes). You are a HELPER of the Codex lane S1B:
that lane owns the acceptance of its obligation; you take ONE named piece off its list and prove it completely.
Work until your target is proved; do not stop at a plan, a survey or a new packaging layer. Hours of work are expected.

Extra rules for helper lanes:
- Write ONLY new files whose names contain `_A1_` (for example `Poincare4DModern/Outer/BKKPR20_Step1_A1_<Topic>.lean`),
  your acceptance file `Poincare4DModern/Accept/A1.lean`, and `coord_lead/W2/A1/`. Never edit a file of another
  lane; import what you need. If you need a change elsewhere, write the request in `coord_lead/W2/INTERFACE_NOTES.md`.
- Builds: one at a time, single target (RULES §4). Sixteen workers share 16 cores: before each build run
  `ps -axo comm | grep -c -E '/lean$'`; if it prints more than 10, wait two minutes and check again.
- If the parent lane proves or replaces your target while you work (check its `coord_lead/W2/S1B/REPORT.md` first
  line and INTERFACE_NOTES at every milestone), switch to the replacement or stop and say so.
- If your target is FALSE or unprovable as typed: prove that (compiled obstruction or precise argument), publish it in
  INTERFACE_NOTES at once, propose the corrected statement, and prove the corrected statement (decision 4).
- Finish with `coord_lead/W2/A1/REPORT.md`: first line `STATUS: CLOSED` or `STATUS: REDUCED (k residuals: names)` or
  `STATUS: REFUTED`, then the exact statements, the `#print axioms` output, files, build commands and results.

## Target
`Poincare4DModern/Accept/A1.lean`: `theorem Poincare4DModern.Accept.a1_closed : Poincare4DModern.Outer.W2SameLevelPlanHyp5D`
(definition: `Outer/BKKPR20_Step1_W2Reduction5D.lean:196`). From a pure index-2/3 bounded-spread Morse structure with
controlled end paths and vertical collars, produce a `W2SurgeryPlan5D` whose terminal structure is pure 2/3 AND
same-level (`F(p) = index(p)` at every critical point). Mathematics: Milnor's rearrangement (h-cobordism lectures
Thm 4.1; in the tree `DiffTop/MorseRearrangement5D.lean : milnor_theorem_4_1_critical_value_shift`), done for a locally
finite family: index-2 critical points have no flow lines between them after a generic change of the gradient-like
field, so their values can be moved independently in control-small compact regions; the same for index 3. Read the S1B
report (`coord_lead/W2/S1B/REPORT.md`, section "Named residuals") for what the plan constructor needs (edit
certificates with finite-layer flow-box barriers).
