Continuation 9 delivery is partial. All fifteen model-to-A1Shape comparisons are proved. The strict outside coordinate record is constructed, and the full frozen outside case follows from the frozen cone case. The local and cone case inhabitants remain open. No counterexample is established.

The strongest new terminal is:
```lean
Poincare4D.SBA5.R4.smoothStage_of_A2certified_of_local_and_cone :
  Poincare4D.ParentCollarLead.pcollA2CertifiedTargetR2 →
  Poincare4D.SBA5.R4.BoundaryLocalCaseTargetR4 →
  Poincare4D.SBA5.R4.BoundaryConeCaseTargetR4 →
  Poincare4D.SmoothStageLead.smoothStageTarget
```
These are exactly its three hypotheses. A1, A4 and the proved parent smoothness suppliers are used through their existing proofs. The terminal has no separate outside-case hypothesis. The requested `smoothStage_of_A2certified` and `parentCompatibilityTargetR4_holds` have not been proved.

`PLAN9.md` agrees with the lead's diagnosis: an arbitrary A1Shape chart does not come with a selected atlas index. No index identification or case restatement is used. The concrete-vs-Formula distinction and broader rim radius are handled explicitly by the shape bridge modules.

`SBA5R4CompatShapes` proves `port_compat_shape`, `outside_compat_shape` and `plumbing_compat_shape`, five branches each. The generic `outside_coordinates_compat_shape` also handles arbitrary OutsideCoordinates with the outer-face bound. `parent_raw_outside_base_lt` supplies that bound from P.off_outer.

`SBA5R4OutsideDecode`, `SBA5R4OutsideRecord` and `SBA5R4OutsideStrict` construct all five OutsideCoordinates fields on a restricted centered parent chart. They use the proved outside supplier, angle windows, physical representative injectivity, chart restrictions, and phase compatibility. `boundaryOutsideCaseTargetR4_of_cone` handles the endpoints using the accepted cone reduction. Thus the strict outside case is discharged, and the complete outside case needs only the cone case.

`SBA5R4ConePinning` proves the physical FullPortRep formula on an ambient neighbourhood of every frozen cone-case point, including phase zero. It combines P.cone_formula, P.outside_formula and periodicity. `SBA5R4PortModelPoint` chooses a concrete port or normal chart at a cReg boundary point and proves compatibility with arbitrary A1Shape. `SBA5R4CaseCone` reduces the frozen cone case to existence of a restricted centered FullPortCoordinates record. That record's existence remains unproved.

`SBA5R4CaseLocal` proves the explicit localParentCoordinates are smooth, constructs smooth inverse data from the proved corner supplier, identifies their literal plumbing formula, and proves exact plumbing chart membership/value whenever the model point is in plumbingDomain. The neighbourhood/domain estimates and the phase endpoint assembly remain unproved. This is not a proof of the frozen local case.

All new modules below have one official receipt, `build/<Module>-001.json`, exit 0. Each official build followed a byte-identical passing probe. The first six shape modules are the accepted continuation-8 checkpoint; the remaining seventeen helpers/terminal and the audit extend it. No new official failed builds occurred.

| Module | Official exit |
| --- | --- |
| SBA5R4ShapeWindows | 0 |
| SBA5R4ShapeNormal | 0 |
| SBA5R4ShapePlumbing | 0 |
| SBA5R4ShapeOuter | 0 |
| SBA5R4ShapePortRep | 0 |
| SBA5R4ShapePortCoordinates | 0 |
| SBA5R4ShapePortGeometry | 0 |
| SBA5R4CompatModel | 0 |
| SBA5R4CompatPort | 0 |
| SBA5R4CompatRim | 0 |
| SBA5R4CompatShapes | 0 |
| SBA5R4LiteralOutside | 0 |
| SBA5R4ParentOutsideFace | 0 |
| SBA5R4ModelNeighborhood | 0 |
| SBA5R4CaseOutside | 0 |
| SBA5R4OutsideDecode | 0 |
| SBA5R4OutsideRecord | 0 |
| SBA5R4OutsideStrict | 0 |
| SBA5R4ConePinning | 0 |
| SBA5R4PortModelPoint | 0 |
| SBA5R4CaseCone | 0 |
| SBA5R4CaseLocal | 0 |
| SBA5R4Close | 0 |
| SBA5AuditR4e | 0 |

`SBA5AuditR4e-001` passes: 572 owned declarations, 428 theorems, cumulative constant closure 83,756; only propext, Quot.sound and Classical.choice. The explicit closure walk throws on unknown constants. Owned declarations are checked for axioms, unsafe/partial declarations and implemented_by. A separate new-root closure of 83,441 constants rejects the old weak-base/residual dependencies. The excluded SBA5R4ParentCompat module is never imported. Exact terminal and outside-reduction types are checked, and the audit rejects claims of the five unproved requested inhabitants.

`python3 SBA5VerifyR4e.py` passes. `VERIFICATION_R4e.json` records receipt/source/snapshot/object/log/environment hashes, preceding passing probes, resources and exact hypotheses. All 19 source/input/statement manifests pass, including SOURCE_R4e_FREEZE.sha256 and INPUTS_R4e_FREEZE.sha256. The latter captures the current read-only A1 inputs used by the new comparisons. The preserved prior manifests are unchanged.

One reference inspection used 62 lines, exceeding the inherited 60-line limit; this is recorded in HANDOFF_R4e_CHECKPOINT_HISTORY.md. Subsequent inspections were bounded. The original poincare_4d_topological theorem remains incomplete. This delivery proves conditional smooth-stage statements, not the original Poincare theorem.
