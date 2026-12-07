# Task W2-A8 — helper lane (Antigravity CLI) — DET pillar B: what an OAI tower is, and the model chart of one kinky-disc layer

Read `coord_lead/RULES.md` first and follow it exactly; then read `coord_lead/W2/INTERFACE_NOTES.md` in full (the entries
marked LEAD are binding decisions; decision 7 explains the helper lanes). You are a HELPER of the Codex lane P1B:
that lane owns the acceptance of its obligation; you take ONE named piece off its list and prove it completely.
Work until your target is proved; do not stop at a plan, a survey or a new packaging layer. Hours of work are expected.

Extra rules for helper lanes:
- Write ONLY new files whose names contain `_A8_` (for example `Poincare4DModern/Core/OAI_A8_<Topic>.lean`),
  your acceptance file `Poincare4DModern/Accept/A8.lean`, and `coord_lead/W2/A8/`. Never edit a file of another
  lane; import what you need. If you need a change elsewhere, write the request in `coord_lead/W2/INTERFACE_NOTES.md`.
- Builds: one at a time, single target (RULES §4). Sixteen workers share 16 cores: before each build run
  `ps -axo comm | grep -c -E '/lean$'`; if it prints more than 10, wait two minutes and check again.
- If the parent lane proves or replaces your target while you work (check its `coord_lead/W2/P1B/REPORT.md` first
  line and INTERFACE_NOTES at every milestone), switch to the replacement or stop and say so.
- If your target is FALSE or unprovable as typed: prove that (compiled obstruction or precise argument), publish it in
  INTERFACE_NOTES at once, propose the corrected statement, and prove the corrected statement (decision 4).
- Finish with `coord_lead/W2/A8/REPORT.md`: first line `STATUS: CLOSED` or `STATUS: REDUCED (k residuals: names)` or
  `STATUS: REFUTED`, then the exact statements, the `#print axioms` output, files, build commands and results.

## Target
Read `coord_lead/W2/P1B/PROMPT.md`, `P1B/CONTINUE2.md`, decision 5 of INTERFACE_NOTES and `P1B/REPORT.md`. Two
deliverables. (1) VERIFY OR CORRECT the lead's reading of the vendored definitions
(`vendor/oai_smooth_sphere/OAI/DifferentialTopology/Handles/{FramedSurface,ResolvedStage,ResolutionFraming,TowerStage,Towers,ExtendStage,DiskFillingCriterion}.lean`):
a `TowerStage` is the resolution of the transverse double points of an immersed disc or surface; in a `partiallyCapped`
stage the `first` torus factor at each site bounds an embedded (possibly twisted) cap and the `second` factor is the
outlet; `Tower.cappingPattern` = two surface stages carrying two layers of kinky discs with self-intersections only.
Write the precise dictionary (which geometric object each field is, what `Admissible` demands) in your REPORT and in
INTERFACE_NOTES. (2) PROVE the chart lemma for one layer: for a smooth immersed framed disc in a smooth 4-manifold with
finitely many transverse self-intersections and embedded boundary (hypotheses exactly as the tree's `CInfFramedDisc`
type and transversality predicates express them — choose them so that P1A/P1B data satisfy them), there are an OAI
`TowerStage .partiallyCapped` in `ℂ × ℂ` and a smooth open embedding of a neighbourhood of its support into the
manifold carrying the stage onto a neighbourhood of the resolved disc with its caps, compatible with a given chart of
the boundary collar. Files importing both `OAI` and `Poincare4DModern` are compiled with the direct `lean` command
described in `coord_lead/W2/P1B/PROMPT.md` (write domain there: `vendor/oai_smooth_sphere/OAIBridge/A8_*.lean` and
`Poincare4DModern/Core/OAI_A8_*.lean`). `Poincare4DModern/Accept/A8.lean`: `theorem a8_closed` = the chart lemma.
