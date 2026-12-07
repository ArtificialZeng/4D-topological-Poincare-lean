# Task W2-A6 — helper lane (Antigravity CLI) — Step 3: the Euclidean neck model module

Read `coord_lead/RULES.md` first and follow it exactly; then read `coord_lead/W2/INTERFACE_NOTES.md` in full (the entries
marked LEAD are binding decisions; decision 7 explains the helper lanes). You are a HELPER of the Codex lane S3:
that lane owns the acceptance of its obligation; you take ONE named piece off its list and prove it completely.
Work until your target is proved; do not stop at a plan, a survey or a new packaging layer. Hours of work are expected.

Extra rules for helper lanes:
- Write ONLY new files whose names contain `_A6_` (for example `Poincare4DModern/Outer/BKKPR20_Step3_A6_<Topic>.lean`),
  your acceptance file `Poincare4DModern/Accept/A6.lean`, and `coord_lead/W2/A6/`. Never edit a file of another
  lane; import what you need. If you need a change elsewhere, write the request in `coord_lead/W2/INTERFACE_NOTES.md`.
- Builds: one at a time, single target (RULES §4). Sixteen workers share 16 cores: before each build run
  `ps -axo comm | grep -c -E '/lean$'`; if it prints more than 10, wait two minutes and check again.
- If the parent lane proves or replaces your target while you work (check its `coord_lead/W2/S3/REPORT.md` first
  line and INTERFACE_NOTES at every milestone), switch to the replacement or stop and say so.
- If your target is FALSE or unprovable as typed: prove that (compiled obstruction or precise argument), publish it in
  INTERFACE_NOTES at once, propose the corrected statement, and prove the corrected statement (decision 4).
- Finish with `coord_lead/W2/A6/REPORT.md`: first line `STATUS: CLOSED` or `STATUS: REDUCED (k residuals: names)` or
  `STATUS: REFUTED`, then the exact statements, the `#print axioms` output, files, build commands and results.

## Target
The module `Outer/BKKPR20_Step3_EuclideanNeckModel5D.lean` (2531 lines) has never compiled (errors and timeouts in the
global blend theorem); S3 compiled its primitives separately as `…EuclideanNeckPrimitives…`. Deliver a compiled
replacement in your own files: every theorem of the original module that the Step 3 neck construction uses (find the
uses by grep in `Outer/BKKPR20_Step3_*`), with IDENTICAL statements under new names (suffix `_A6`), on the three standard
axioms. Do not edit the original. If a statement of the original is false as typed (S3 found a wrong stretch identity
there: the north-cap stretch is δ⁻¹), prove the corrected statement and document the difference.
`Poincare4DModern/Accept/A6.lean`: one `theorem a6_closed` stating the global blend theorem (the last and main
statement of the module), proved.
