Continuation 10: cone/outside and strict local are proved; only the two local endpoints remain.

Final theorem:
Poincare4D.SBA5.R4.smoothStage_of_A2certified_of_endpoints
has exactly Poincare4D.ParentCollarLead.pcollA2CertifiedTargetR2 and Poincare4D.SBA5.R4.LocalEndpointTargetR4 as hypotheses, concluding Poincare4D.SmoothStageLead.smoothStageTarget. The requested one-input theorem remains unproved. The original Poincare theorem remains incomplete.

Completed cone: SBA5R4ConeComplete.boundaryConeCaseTargetR4_holds, with no extra record or compatibility hypothesis. PortRecordBridge constructs the complete restricted FullPortCoordinates record. DiskInverse provides the point-centered jDisk inverse and derivative invertibility at positive radii. ConeRadii proves both radii positive at every frozen boundary cone point. PhysicalInverse composes derivatives and constructs the local record. The accepted cone_neighborhood_fullPort supplies physical pinning through phase zero. boundaryOutsideCaseTargetR4_holds is also proved.

Completed strict local: SBA5R4LocalStrict.common_strict_local, for eta0 < re < 1/2-eta0. LocalInverseBridge proves localParentCoordinates invertible in differential at every parent point including boundary. LocalBounds first proves the closed sigma bound from P.local_formula, then uses the OpenBound open-slice lemma to obtain a strict bound at strict local phases. LocalTransition proves the two chart identities and both smooth transition directions. LocalStrict chooses a plumbing window stable on an open neighbourhood and applies the shape compatibility family.

Endpoint progress: EndpointWeight.endpoint_weight_zero_nearby and endpoint_polar_single_formula prove the actual ambient neighbourhood identity jPolarR2 = jLocalR2. EndpointFlat proves zero cutoff value/differential, conditional redesign smoothness, and equality of differentials at |X|=eta0. Its local/regDepth smoothness premises are explicit; no unconditional smoothness of jLocalR at the endpoint is claimed.

Remaining work: construct HasCommonBoundaryChart at re=eta0 and re=1/2-eta0. Merge P.cone_formula and P.local_formula into the single physical jLocalR2 expression. Reproduce the generic patchCoord_jLocalR/jDisk_jLocalR coordinate identities if needed (PCTS objects are not on the prepared path). Then prove smoothness and nonsingularity at the depth-zero endpoint and apply the port-record/common-chart bridges. Since the certificate excludes |X|=eta0, it cannot simply be applied there.

Be careful at sigma=0: localParentCoordinates are smooth and have invertible derivative, but the physical port-polar radius map contains sqrt(sigma^2+D^2). Either show the frozen collar data excludes this endpoint corner configuration or use plumbing coordinates through it. No counterexample has been established, and no corner exclusion is assumed.

LocalEndpointTargetR4, in source/SBA5R4EndpointGap.lean, freezes exactly the two missing common-chart conclusions with the original source/shape/certificate hypotheses. ENDPOINT_FREEZE_R4f.sha256 freezes its officially compiled source. Close2 proves BoundaryLocalCaseTargetR4 iff LocalEndpointTargetR4 and the two-input terminal. All other frozen interfaces/manifests are unchanged.

REPORT.md lists one exact candidate 40–70-line Mathlib-level task: fullPort_record_of_open_smooth_model. Use ContDiffOn.continuousOn_fderiv_of_isOpen and ContinuousLinearMap.isOpen_setOfPred_isInvertible, then the proved pointwise record factory. That statement is a suggested unproved subtask, not an imported theorem or a new axiom.

Import probe 183: PCTSEdgeCompat unavailable on this scope's prepared Lean path. No environment changes or waiting. Generic point-centered polar and cutoff-jet arguments were adapted locally from the read-only source, with attribution. Do not import the excluded SBA5R4ParentCompat (three old official strikes); its source is unchanged.

All 16 new official receipts (the 15 modules in R4f_MODULES.json plus SBA5AuditR4f) are -001, exit 0, each preceded by a byte-identical passing probe. No new official failed builds. AuditR4f-001 exits 0: 620 owned declarations, 474 theorems, closure 83,816, std3 only; unknown-constant walk throws; post-R4c new-root closure rejects old weak-base/residual dependencies. The cone/outside proofs and exact two-input terminal type are checked, and unproved endpoint/full-local/parent/one-input inhabitants are absent.

SBA5VerifyR4f.py and VERIFICATION_R4f.json verify receipt/source/snapshot/object/log/environment hashes, prior probes, resources, source line bounds and 22 manifests. Source/input freezes are SOURCE_R4f_FREEZE.sha256 and INPUTS_R4f_FREEZE.sha256. Previous report and per-module journals are preserved in REPORT_R4e_WITH_R4f_CHECKPOINTS_20261116.md and HANDOFF_R4f_CHECKPOINT_HISTORY.md.

Instruction deviation: an initial symbol-search call produced oversized truncated output; subsequent calls were bounded more tightly. No writes outside scope, network, subagents, installs, state-changing Git or environment edits were used.
