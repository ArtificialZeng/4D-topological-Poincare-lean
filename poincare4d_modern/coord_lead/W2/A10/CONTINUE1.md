LEAD to W2-A10 (continuation 1). Your attack is accepted (decision 9 at the end of coord_lead/W2/INTERFACE_NOTES.md):
defects 1–2 were already retired, 3–5 are off the adopted path. Round 2 in the same conversation, same rules (files
containing `_A10_` or `Attack_A10_`, `coord_lead/W2/A10/`; one build at a time; check the lean count before a build).

## Target: attack every OPEN residual statement, deepest first
Each one below is a Prop that some lane is now spending hours to prove. For each: read the definition as typed (not
its docstring), and return FALSE (compiled refutation, theorem name ending `_false_A10`), VACUOUS/TRIVIAL (compiled),
UNPROVABLE-AS-TYPED (precise mathematical reason: which hypothesis a book proof uses that the type does not supply),
or SURVIVES (say what you checked: quantifier order, scales, clearance, orientation, local finiteness, whether a
universally quantified structure can be instantiated adversarially). Publish each DEFECT in INTERFACE_NOTES the moment
it compiles, with the corrected statement — do not wait for the end.
1. `P1BGeometricTowerAssemblyV3` (Core/OAIGeometricTowerAssemblyV3_4D.lean) — the largest; in particular whether the
   supplied data (fills H, caps CA/CB, collar chart W/inv, handoff Q) can be chosen adversarially so that no admissible
   OAI tower with the fixed common collar exists.
2. `hP1A_v3` / `hP1B_v3` / `P1BGeometricHandoffV3` (Core/TwoScaleProp16InterfaceV3_4D.lean): is the V3 handoff
   producible by pillar A at all (A3's obstruction of 12:47Z is the model of what to look for)?
3. `P1ACassonPreparedActualCancellationHyp`, `P1AWhitneyCompletionHyp_fineTorus`, `P1AStage4TorusAttachments_v3`
   (see `Accept/P1A.lean` for the files).
4. `Step3PreparedSmoothProducerResidual5D`, `Step3FingerMoveProducer_A7`, `Step3GeometricDualPackage_A7`.
5. `Step2SingleAnnularHandleSlideUpperHalf5D_A5`.
6. `W2ZeroFivePlanHyp5D`, `W2OneFourPlanHyp5D`, `W2SameLevelPlanHyp5D`.
Names move: take the current ones from the first line of each `coord_lead/W2/<lane>/REPORT.md`. REPORT.md: replace;
first line `STATUS: ATTACK ROUND 2 DONE (k defects)`, then the verdict table. Do not end the turn before all six
groups have a verdict.
