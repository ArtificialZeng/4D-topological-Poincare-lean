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

Continuation 11 checkpoint: OpenModel probe 213 exits 0. fullPort_record_of_open_smooth_model is proved from continuity of the derivative, openness of invertibility, and the accepted pointwise record bridge.

OpenModel-001 official exit 0. GraphStrict probe 215 exits 0: sqrt-error monotonicity gives strict left/right inequalities for smoothGraph at positive regularised depth. These are endpoint sign estimates; no endpoint case is claimed yet.

GraphStrict-001 official exit 0. EndpointScale probe 220 exits 0. For the negative sign, the frozen cone formula itself forces eta0 <= gap/(2*(pi+2*gap)): otherwise points approaching the inner tube boundary have negative local sigma in the left cone, contradicting cReg. This supplies the missing scale bound without a new hypothesis.

EndpointScale-001 officially exits 0. LocalPolarCoords probe 223 exits 0: algebraic polar/corner read-write identities and smoothness away from sigma=0 are proved. These transfer local coordinate invertibility to the local polar map.

LocalPolarCoords-001 official exit 0. EndpointSigma probe 226 and LocalPolarDeriv probe 227 exit 0. The frozen collar forces nonzero, correctly signed local sigma at both endpoints; the corner-to-polar coordinate identities give smoothness and invertible differential of jLocalR there. Thus the possible endpoint corner configuration is excluded by proved bounds, not a new hypothesis.

EndpointSigma-001 and LocalPolarDeriv-001 official exits 0. LocalPortPin probe 230 exits 0: the actual local formula is represented in the full port map whenever the proved endpoint sigma sign and positive radii hold; the port/plumbing coordinate algebra and boundary coherence are included.

LocalPortPin-001 official exit 0. EndpointData probe 232 exits 0: the physical endpoint model has invertible derivative at the depth-zero point, and is smooth on an ambient neighbourhood. The flat-cutoff jet and the proved nonzero sigma supply nonsingularity through the closed endpoint.

EndpointData-001 official exit 0. EndpointPin probe 234 exits 0: the endpoint physical model represents P.G on a two-sided neighbourhood of both endpoints in full-port coordinates, and the base radius at the endpoint is strictly above normalRadius. Thus the record/common-chart factory now applies without a residual.

EndpointPin-001 official exit 0. Endpoint probe 235 exits 0: endpoint_fullPort_record and common_endpoint prove both frozen endpoint common-chart conclusions with no new hypothesis, via the two-sided physical model and open-model bridge. Close3 assembles the remaining target inhabitants and single-input terminal next.

Endpoint-001 official exit 0. Close3 probe 237 exits 0. localEndpointTargetR4_holds, boundaryLocalCaseTargetR4_holds and parentCompatibilityTargetR4_holds are proved; smoothStage_of_A2certified has exactly pcollA2CertifiedTargetR2 as input. No boundary residual remains.

Close3-001 officially exits 0. AuditR4g probe 238 exits 0: 673 owned declarations, 524 theorems, cumulative closure 83,878; only propext, Quot.sound, Classical.choice. Exact endpoint/local/parent inhabitants and the single-input terminal are checked; old weak-base/residual dependencies are rejected in the post-R4c root walk.

AuditR4g-001 officially exits 0. SBA5VerifyR4g.py passes all 12 new receipts, Lean 4.35.0 compiler paths, source/snapshot/object/log/environment hashes, prior byte-identical passing probes, resources, line bounds and 24 manifests. Continuation 11 proof objective is complete.
