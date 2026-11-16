Continuation 11 — completed; the frozen endpoint residual is discharged.

The exact final theorem is:
Poincare4D.SBA5.R4.smoothStage_of_A2certified :
  Poincare4D.ParentCollarLead.pcollA2CertifiedTargetR2 →
  Poincare4D.SmoothStageLead.smoothStageTarget.
Its only hypothesis is pcollA2CertifiedTargetR2. This delivery does not prove that A2 input or the original poincare_4d_topological theorem; the latter remains incomplete.

source/SBA5R4Close3.lean proves localEndpointTargetR4_holds, boundaryLocalCaseTargetR4_holds and parentCompatibilityTargetR4_holds without additional global hypotheses, then supplies the endpoint proof to the accepted conditional assembly. No local, cone, outside or parent-compatibility residual remains. The original frozen endpoint statement was not edited.

The key endpoint geometry is now proved. For sign k=true, negative_collar_scale_bound derives eta0 <= gap/(2*(pi+2*gap)) from P.cone_formula. A larger window gives near-core annulus points with negative sigma in the left cone, contradicting cReg. GraphStrict and EndpointSigma then prove the correct strict sigma sign at both endpoints. For sign k=false, the explicit linear local base and eta0<=1/32 suffice. Thus sigma=0 at an endpoint is excluded from the frozen collar data, without a new hypothesis.

LocalPolarCoords gives algebraic corner/polar read-write identities and their smoothness off sigma=0. LocalPolarDeriv transfers the proved local-coordinate differential invertibility to jLocalR. EndpointData transfers it across the zero cutoff jet to jLocalR2 and then through jDisk; it also supplies ambient neighbourhood smoothness. LocalPortPin proves physical local pinning in the full port map. EndpointPin merges cone and local pinning on a two-sided neighbourhood. OpenModel constructs the full-port record; Endpoint supplies the common chart against every A1Shape. Both closed endpoint phases are covered.

All 12 new official receipts (11 proof modules listed in R4g_MODULES.json plus SBA5AuditR4g) are -001, exit 0, each preceded by a byte-identical passing probe. No new official failed builds. All modules are <=300 lines and use Lean 4.35.0 through the prepared wrappers.

SBA5AuditR4g-001 exits 0: 673 owned declarations, 524 theorems, closure 83,878, only propext/Quot.sound/Classical.choice. Unknown closure constants throw. The post-R4c new-root closure rejects the old weak-base/residual dependencies. Exact closed target inhabitants and the single-input terminal type are checked. Do not import SBA5R4ParentCompat: the excluded old three-strike evidence source remains unchanged.

SBA5VerifyR4g.py and VERIFICATION_R4g.json verify the 12 new receipt/source/snapshot/object/log/environment hashes, prior passing probes, compiler paths, resource caps, source line bounds and 24 manifests. SOURCE_R4g_FREEZE.sha256 and INPUTS_R4g_FREEZE.sha256 freeze the new sources/inputs. No new gap freeze is needed; all former statement freezes remain unchanged.

PCTSEdgeCompat import probe 214 still fails on this prepared path. Generic read-only coordinate arguments were reproduced locally with attribution. Optional Pi.Bounds import probe 222 failed and was removed in favour of available Real.two_le_pi. No path, environment or toolchain edit was made. Failed probes are not official strikes.

PLAN11.md and REPORT.md describe the final route. Previous accepted report and per-module checkpoint history are preserved in REPORT_R4f_WITH_R4g_CHECKPOINTS_20261116.md and HANDOFF_R4g_CHECKPOINT_HISTORY.md. No counterexample was needed. No network, subagents, installs, state-changing Git or writes outside this scope were used. Inspections were bounded in this continuation.
