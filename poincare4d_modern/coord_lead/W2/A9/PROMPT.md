# Task W2-A9 — helper lane (Antigravity CLI) — final wiring against the V2 pipeline

Read `coord_lead/RULES.md` first and follow it exactly; then read `coord_lead/W2/INTERFACE_NOTES.md` in full (the entries
marked LEAD are binding decisions; decision 7 explains the helper lanes). You are a HELPER of the Codex lane F1:
that lane owns the acceptance of its obligation; you take ONE named piece off its list and prove it completely.
Work until your target is proved; do not stop at a plan, a survey or a new packaging layer. Hours of work are expected.

Extra rules for helper lanes:
- Write ONLY new files whose names contain `_A9_` (for example `Poincare4DModern/Final/MasterReduction_A9_<Topic>.lean`),
  your acceptance file `Poincare4DModern/Accept/A9.lean`, and `coord_lead/W2/A9/`. Never edit a file of another
  lane; import what you need. If you need a change elsewhere, write the request in `coord_lead/W2/INTERFACE_NOTES.md`.
- Builds: one at a time, single target (RULES §4). Sixteen workers share 16 cores: before each build run
  `ps -axo comm | grep -c -E '/lean$'`; if it prints more than 10, wait two minutes and check again.
- If the parent lane proves or replaces your target while you work (check its `coord_lead/W2/F1/REPORT.md` first
  line and INTERFACE_NOTES at every milestone), switch to the replacement or stop and say so.
- If your target is FALSE or unprovable as typed: prove that (compiled obstruction or precise argument), publish it in
  INTERFACE_NOTES at once, propose the corrected statement, and prove the corrected statement (decision 4).
- Finish with `coord_lead/W2/A9/REPORT.md`: first line `STATUS: CLOSED` or `STATUS: REDUCED (k residuals: names)` or
  `STATUS: REFUTED`, then the exact statements, the `#print axioms` output, files, build commands and results.

## Target
Read `coord_lead/W2/F1/PROMPT.md` (the engineering task: vendor the old Layer A so that the master reduction
compiles) and decision 6 of INTERFACE_NOTES. Lane F1 (DeepSeek) is slow; you do the same job independently in a
SEPARATE directory `vendor/layer_a2/` (never touch `vendor/layer_a/`), and against the NEW consumer: write
`Poincare4DModern/Final/MasterReductionV2.lean` with

```
theorem Poincare4DModern.Final.poincare_4d_topological_of_active_BKKPR20_pipeline_v2
    (hDET : TwoScaleGenuineSmoothCInfDETStatement) (hStep1B : BKKPR20Step1BObligation5D_v2)
    (hStep2 : BKKPR20Step2Obligation5D_v2) (hStep3 : BKKPR20Step3Obligation5D_preparedNecks)
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (h : M ≃ₕ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)
```

(the proof is the frozen `Final/MasterReduction.lean` with `cappedCylinder_product_of_active_BKKPR20_preparedNecks_pipeline_v2_5d`
in place of the old consumer). This helper may write `vendor/layer_a2/`, that one file, and `coord_lead/W2/A9/`.
Compile by the direct `lean` command of the F1 prompt; record the command and the `#print axioms` output. CLOSED when
the theorem compiles on the three standard axioms and `vendor/layer_a2/SOURCES.md` lists every copied file with its
source path and SHA-256.
