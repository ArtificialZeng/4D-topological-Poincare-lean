Continuation 11 is complete. The frozen LocalEndpointTargetR4 is proved, parent compatibility is proved, and the smooth-stage terminal has only certified A2 as a hypothesis. No endpoint counterexample or extra interface hypothesis is needed.

The exact terminal type is:
```lean
Poincare4D.SBA5.R4.smoothStage_of_A2certified :
  Poincare4D.ParentCollarLead.pcollA2CertifiedTargetR2 →
  Poincare4D.SmoothStageLead.smoothStageTarget
```
Its hypothesis list contains exactly one proposition: Poincare4D.ParentCollarLead.pcollA2CertifiedTargetR2. This is a conditional smooth-stage theorem. It is not a proof of certified A2 itself or of the original poincare_4d_topological theorem, which remains incomplete.

SBA5R4Close3 also proves, without additional global hypotheses:
```lean
localEndpointTargetR4_holds : LocalEndpointTargetR4
boundaryLocalCaseTargetR4_holds : BoundaryLocalCaseTargetR4
parentCompatibilityTargetR4_holds : ParentCompatibilityTargetR4
```
The formerly frozen endpoint residual is discharged by a proof in a new module. Its statement file and all earlier freezes remain unchanged.

SBA5R4OpenModel proves fullPort_record_of_open_smooth_model, the previously suggested calculus bridge. Continuity of fderiv on the open smooth model and openness of invertibility give eventual nonsingularity; the accepted pointwise record factory constructs the FullPortCoordinates record.

The endpoint corner issue is resolved from the frozen collar fields. For the negative sign, EndpointScale proves eta0 <= gap/(2*(pi+2*gap)). If the scale were larger, a fixed left-cone phase and annulus points approaching the tube radius would have negative local sigma while the frozen cone formula requires cReg. GraphStrict proves strict inequalities for smoothGraph at positive regularised depth. EndpointSigma combines these facts with the positive-sign explicit formula to prove the correctly signed, nonzero local sigma at both endpoint phases. The scale restriction is a proved consequence, not an extra assumption.

LocalPolarCoords gives explicit algebraic read/write maps between corner coordinates and the local port-polar point. Their smoothness away from sigma=0 and the proved local-coordinate differential invertibility imply local_polar_derivative_invertible. EndpointData uses the accepted zero cutoff jet to transfer nonsingularity to jLocalR2 at the endpoint, composes with the physical jDisk derivative, and proves ambient smoothness on a neighbourhood. The nonzero radii and angular inverse requirements are supplied by the proved point-centered disk inverse and boundary radii bounds.

LocalPortPin proves the actual patchCoord/jLocalR algebra and full-port representation of the pinned local formula using port coherence. EndpointPin merges that representation with the cone formula on the other side, using endpoint_polar_single_formula and the cutoff's vanishing outside the box. This gives the physical model on a two-sided neighbourhood, including depth-zero points. Endpoint constructs its full-port record through OpenModel, then a common boundary chart compatible with every arbitrary A1Shape through the accepted shape comparison family. Close3 plugs the resulting endpoint proof into the accepted assembly.

PCTSEdgeCompat remains unavailable on this prepared Lean path (probe 214). Read-only generic coordinate identities were adapted locally with attribution and proved in Lean. An attempted optional Mathlib.Analysis.Real.Pi.Bounds import also lacked an object (probe 222); the import was removed and the already available Real.two_le_pi was used. No environment or toolchain changes were made. These failed probes are not official strikes.

All new modules below have one official receipt, build/<Module>-001.json, exit 0, after a byte-identical passing probe. Every source module has at most 300 lines. New official failed builds: 0.

| Module | Official exit |
| --- | --- |
| SBA5R4OpenModel | 0 |
| SBA5R4GraphStrict | 0 |
| SBA5R4EndpointScale | 0 |
| SBA5R4EndpointSigma | 0 |
| SBA5R4LocalPolarCoords | 0 |
| SBA5R4LocalPolarDeriv | 0 |
| SBA5R4LocalPortPin | 0 |
| SBA5R4EndpointData | 0 |
| SBA5R4EndpointPin | 0 |
| SBA5R4Endpoint | 0 |
| SBA5R4Close3 | 0 |
| SBA5AuditR4g | 0 |

SBA5AuditR4g-001 passes: 673 owned declarations, 524 theorems, cumulative constant closure 83,878; only propext, Quot.sound and Classical.choice. The explicit closure walk throws on unknown constants. Owned declarations are checked for new axioms, unsafe/partial declarations and implemented_by. The post-R4c new-root closure (83,653 constants) rejects the old weak-base/residual dependencies. The excluded SBA5R4ParentCompat module is not imported, and its evidence source remains unchanged. Exact endpoint/local/parent target inhabitants and the single-input terminal type are checked.

SBA5VerifyR4g.py passes. VERIFICATION_R4g.json records all 12 new receipt/source/snapshot/object/log/environment hashes, preceding passing probes, Lean 4.35.0 compiler paths, resources, line bounds, and the exact terminal hypothesis. All 24 manifests pass. New source/input freezes are SOURCE_R4g_FREEZE.sha256 and INPUTS_R4g_FREEZE.sha256. No new gap statement was introduced. Earlier frozen files were preserved.

PLAN11.md records the checked route. Per-module checkpoints and the preceding accepted report/handoff are preserved in REPORT_R4f_WITH_R4g_CHECKPOINTS_20261116.md and HANDOFF_R4g_CHECKPOINT_HISTORY.md. Inspections in this continuation were bounded; no output-control deviation was observed. No network, subagents, installs, state-changing Git, writes outside scope or environment edits were used.
