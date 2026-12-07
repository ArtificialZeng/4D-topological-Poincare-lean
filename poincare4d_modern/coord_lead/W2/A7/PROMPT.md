# Task W2-A7 — helper lane (Antigravity CLI) — Step 3: locally finite finger moves producing geometric duals (N4)

Read `coord_lead/RULES.md` first and follow it exactly; then read `coord_lead/W2/INTERFACE_NOTES.md` in full (the entries
marked LEAD are binding decisions; decision 7 explains the helper lanes). You are a HELPER of the Codex lane S3:
that lane owns the acceptance of its obligation; you take ONE named piece off its list and prove it completely.
Work until your target is proved; do not stop at a plan, a survey or a new packaging layer. Hours of work are expected.

Extra rules for helper lanes:
- Write ONLY new files whose names contain `_A7_` (for example `Poincare4DModern/Outer/BKKPR20_Step3_A7_<Topic>.lean`),
  your acceptance file `Poincare4DModern/Accept/A7.lean`, and `coord_lead/W2/A7/`. Never edit a file of another
  lane; import what you need. If you need a change elsewhere, write the request in `coord_lead/W2/INTERFACE_NOTES.md`.
- Builds: one at a time, single target (RULES §4). Sixteen workers share 16 cores: before each build run
  `ps -axo comm | grep -c -E '/lean$'`; if it prints more than 10, wait two minutes and check again.
- If the parent lane proves or replaces your target while you work (check its `coord_lead/W2/S3/REPORT.md` first
  line and INTERFACE_NOTES at every milestone), switch to the replacement or stop and say so.
- If your target is FALSE or unprovable as typed: prove that (compiled obstruction or precise argument), publish it in
  INTERFACE_NOTES at once, propose the corrected statement, and prove the corrected statement (decision 4).
- Finish with `coord_lead/W2/A7/REPORT.md`: first line `STATUS: CLOSED` or `STATUS: REDUCED (k residuals: names)` or
  `STATUS: REFUTED`, then the exact statements, the `#print axioms` output, files, build commands and results.

## Target
Read `coord_lead/W2/S3/REPORT.md` and the definition `Step3PreparedProducerResidual5D`
(`Outer/BKKPR20_Step3_PreparedGeometryResidual5D.lean:110`). Its first component is the production of updated Step 2
data `A'` by global, locally finite, controlled finger moves so that the belt and attaching spheres acquire geometric
duals and the complements become controlled-π₁-null (BKKPR Ch. 20 Step 3, pp. 285–287; Freedman–Quinn §7.7; blocker N4
of `docs/CLAUDE_OPUS_AUDIT3_OUTER_AND_P1A_20261203.md`; compiled local material: `…Step3_FingerMoveDuals5D`,
`…FingerMoveDualsPart2_5D`, `…HalfComplementLoopFilling5D`). Isolate exactly that component as a named Prop
`Step3FingerMoveProducer_A7` such that `Step3PreparedProducerResidual5D` follows from it together with the remaining
components (collars, neck witness) — publish the statement in INTERFACE_NOTES before proving, so that S3 builds on it —
then PROVE it. `Poincare4DModern/Accept/A7.lean`: `theorem a7_closed : Step3FingerMoveProducer_A7`.
