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

Continuation 10 checkpoint: PortRecordBridge probe 186 exits 0; it constructs all FullPortCoordinates fields from local smooth physical model/inverse data and a FullPortRep pinning. Edge import probe 183 fails because the PCTS objects are not on this prepared path.

PortRecordBridge-001 officially exits 0. DiskInverse probe 189 exits 0: a point-centered polar decoder gives the smooth local left inverse and invertible derivative of jDisk at every positive-radii point, without jPolarOK or a fixed angular window.

DiskInverse-001 official exit 0. PhysicalInverse probe 191 exits 0: it turns a pointwise smooth physical model with invertible derivative on a parent neighbourhood into the full restricted port coordinate record, using the inverse function theorem at every admitted overlap point.

ConeRadii probe 194 exits 0. Both polar radii are positive at every frozen depth-zero cone point: the profile/cutoff bounds give nonnegative base and positive normal radii, and cReg excludes zero base radius.

PhysicalInverse-001 and ConeRadii-001 official exits 0. ConeComplete probe 197 exits 0: boundaryConeCaseTargetR4_holds is proved without a coordinate-record hypothesis; boundaryOutsideCaseTargetR4_holds follows. The certificate, positive polar radii, physical inverse and neighbourhood pinning now construct the entire record.

ConeComplete-001 official exit 0. LocalInverseBridge probe 198 exits 0: localParentCoordinates have invertible derivative at every admitted parent point, including depth zero, using the ambient neighbourhood left inverse of the corner supplier.

LocalInverseBridge-001 official exit 0. OpenBound probe 199 exits 0: an open model set whose height slice obeys a closed bound on another coordinate obeys the strict bound at each point. This will obtain the plumbing window without separate sign-specific graph estimates.

OpenBound-001 official exit 0. TransitionExtensions probe 201 exits 0, translating smooth ambient forward/inverse transition extensions and their actual-source identities directly into Compat.

TransitionExtensions-001 official exit 0. LocalBounds probe 203 exits 0: the closed local formula gives |sigma| <= gap; the open-slice argument and local derivative invertibility strengthen this to |sigma| < gap at every strict local phase boundary point. This removes the sign-specific quantitative window obstruction.

LocalBounds-001 official exit 0. LocalTransition probe 204 exits 0: both parent/plumbing transition identities and both smoothness directions imply Compat on the restricted parent source whenever the local model stays in its plumbing window.

LocalTransition-001 official exit 0. LocalStrict probe 206 exits 0: common_strict_local proves the common-chart conclusion at every strict local phase boundary point, including both source-localised smooth transitions. Only the two closed local endpoints remain in the frozen local case.

LocalStrict-001 official exit 0. EndpointFlat probe 208 exits 0: the cutoff and its differential vanish at the endpoint, the redesign is smooth when its local/regDepth constituents are smooth, and its differential equals the local differential. These are explicit calculus bridges, not an endpoint case inhabitant. EndpointGap probe 209 exits 0 and isolates exactly the two endpoint common-chart conclusions.

EndpointWeight probe 210 exits 0: jWeightR is identically zero on an ambient neighbourhood of each endpoint, so jPolarR2 agrees with the single jLocalR2 formula there. This is an actual neighbourhood identity, not only a value/jet identity.

EndpointFlat-001 and EndpointGap-001 official exits 0; EndpointGap is frozen in ENDPOINT_FREEZE_R4f.sha256. Close2 probe 211 exits 0: the full local case is equivalent to LocalEndpointTargetR4, and smoothStage_of_A2certified_of_endpoints has exactly certified A2 plus this two-endpoint target. The one-input terminal is not proved.

Close2-001 officially exits 0. AuditR4f probe 212 exits 0: 620 owned declarations, 474 theorems, cumulative closure 83,816; std3 only. Cone/outside unconditional case proofs are checked; the remaining endpoint inhabitant and one-input terminal are explicitly absent.

AuditR4f-001 officially exits 0. SBA5VerifyR4f.py passes all 16 new receipt/source/snapshot/object/log/environment/probe checks and 22 manifests. The only remaining case proposition is the frozen LocalEndpointTargetR4; no endpoint counterexample has been established.
