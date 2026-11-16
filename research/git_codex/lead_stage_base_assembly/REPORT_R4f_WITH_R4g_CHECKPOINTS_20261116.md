Continuation 10 is partial: the cone case and outside case are proved, and the strict local case is proved. Only the two local endpoint common-chart conclusions remain. No endpoint counterexample has been established.

The strongest terminal is:
```lean
Poincare4D.SBA5.R4.smoothStage_of_A2certified_of_endpoints :
  Poincare4D.ParentCollarLead.pcollA2CertifiedTargetR2 →
  Poincare4D.SBA5.R4.LocalEndpointTargetR4 →
  Poincare4D.SmoothStageLead.smoothStageTarget
```
These are exactly its two hypotheses. The requested one-input `smoothStage_of_A2certified`, unconditional parent compatibility and full local-case inhabitant remain unproved.

`boundaryConeCaseTargetR4_holds` is proved in SBA5R4ConeComplete. The FullPortCoordinates record is constructed from the physical jDisk/jPolarR2 map, its local inverse, and cone_neighborhood_fullPort. ConeRadii proves positive polar radii at depth zero from the profile/cutoff bounds and cReg. DiskInverse supplies the point-centered angular inverse without assuming jPolarOK. PhysicalInverse composes invertible derivatives and applies the inverse function theorem at admitted overlap points. The resulting `boundaryOutsideCaseTargetR4_holds` has no remaining case hypothesis.

`common_strict_local` proves the common-chart conclusion whenever eta0 < re < 1/2-eta0. LocalInverseBridge proves the local coordinate differential invertible through depth zero. LocalBounds obtains the strict sigma window from the pinned closed-cross bounds and an open-slice argument; it avoids separate positive/negative smoothGraph estimates. LocalTransition proves both transition identities and both smoothness directions. LocalStrict constructs a plumbing window stable on an open parent neighbourhood and applies plumbing_compat_shape.

EndpointWeight proves jWeightR = 0 on an ambient neighbourhood of each endpoint and hence jPolarR2 = jLocalR2 there. EndpointFlat proves that jCut and its differential vanish at the edge; it proves smoothness and equality of the redesign/local differentials under explicitly displayed local/regDepth smoothness premises. This does not establish those local polar premises or the physical parent pinning at the endpoint. In particular, no endpoint common-chart construction is claimed.

LocalEndpointTargetR4 is exactly the original local case restricted to re = eta0 or re = 1/2-eta0. Close2 proves BoundaryLocalCaseTargetR4 iff LocalEndpointTargetR4 using the strict construction. The new statement is officially compiled and frozen in ENDPOINT_FREEZE_R4f.sha256. Its source SHA-256 is d8e5922df58f8455e757edb590a92b37cdbfc47826089cc5bcbfd6530d619a27. No older frozen statement was edited.

PCTSEdgeCompat was tested by probe 183 and is not importable on this scope's prepared path. No path or environment changes were made. Generic polar-inverse and flat-cutoff arguments were reproduced locally with attribution to the read-only PCTS sources. PreparedTube negative-depth results have not been applied to arbitrary certified boundary collars.

All new modules below have one official receipt, build/<Module>-001.json, exit 0, following a byte-identical passing probe. Every module is at most 300 lines. New official failed builds: 0.

| Module | Official exit |
| --- | --- |
| SBA5R4PortRecordBridge | 0 |
| SBA5R4DiskInverse | 0 |
| SBA5R4PhysicalInverse | 0 |
| SBA5R4ConeRadii | 0 |
| SBA5R4ConeComplete | 0 |
| SBA5R4LocalInverseBridge | 0 |
| SBA5R4OpenBound | 0 |
| SBA5R4TransitionExtensions | 0 |
| SBA5R4LocalBounds | 0 |
| SBA5R4LocalTransition | 0 |
| SBA5R4LocalStrict | 0 |
| SBA5R4EndpointFlat | 0 |
| SBA5R4EndpointWeight | 0 |
| SBA5R4EndpointGap | 0 |
| SBA5R4Close2 | 0 |
| SBA5AuditR4f | 0 |

SBA5AuditR4f-001 passes: 620 owned declarations, 474 theorems, cumulative constant closure 83,816; only propext, Quot.sound and Classical.choice. The explicit walk throws on unknown constants. It checks owned safety/axioms/implemented_by and rejects old weak-base/residual dependencies for the post-R4c new-root closure (83,592 constants). The excluded SBA5R4ParentCompat is not imported, and its evidence source is unchanged. Exact cone/outside case and two-input terminal types are checked. The unproved endpoint/full-local/parent/one-input claims are explicitly absent.

SBA5VerifyR4f.py passes; VERIFICATION_R4f.json records the 16 new receipt/source/snapshot/object/log/environment hashes, preceding probes, resources, conclusions and hypotheses. All 22 manifests pass. New freezes are SOURCE_R4f_FREEZE.sha256, INPUTS_R4f_FREEZE.sha256 and ENDPOINT_FREEZE_R4f.sha256. Prior delivery and per-module checkpoints are preserved in REPORT_R4e_WITH_R4f_CHECKPOINTS_20261116.md and HANDOFF_R4f_CHECKPOINT_HISTORY.md.

A candidate 40–70-line Mathlib-level task for a weaker prover is the following open-model version of the proved pointwise record bridge. This statement is NOT currently a Lean theorem in this delivery:
```lean
theorem fullPort_record_of_open_smooth_model
    {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}
    (P : ParentCollarR2 sign k N) (q : Ambient)
    (hq : q ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε)
    (a : FiniteKinkPorts.Label n) (F : Ambient → Ambient)
    (V : Set Ambient) (hV : IsOpen V) (hqV : q ∈ V)
    (hF : ContDiffOn ℝ ∞ F V)
    (hi : (fderiv ℝ F q).IsInvertible)
    (hrep : ∀ r ∈ V,
      r ∈ parentPiece (ExplicitFiniteGeneratorTubes.radius sign k) P.ε →
      SBase.FullPortRep sign a (F r) (P.G r)) :
    ∃ U : Set (SBase.Block sign), ∃ hU : IsOpen U, P.G q ∈ U ∧
      Nonempty (SBase.FullPortCoordinates sign a
        ((rawParentChart P q.1.re).restr U))
```
Use ContDiffOn.continuousOn_fderiv_of_isOpen and ContinuousLinearMap.isOpen_setOfPred_isInvertible to obtain eventual derivative invertibility, then apply fullPort_record_of_local_diffeomorphism. This removes the need to prove nonsingularity separately at every nearby admitted point. It is only calculus glue; the endpoint's physical pinning and local polar smoothness/nonsingularity still need geometry.

The endpoint analysis must also address the possible local corner sigma = 0. Smoothness of localParentCoordinates alone does not directly imply smoothness of the physical port-polar radii there. Either exclude that configuration from the frozen collar data or work in plumbing coordinates through the corner. No exclusion is assumed in this delivery.

An initial symbol-search call produced oversized truncated output; subsequent calls were reduced. This output-control deviation is recorded in HANDOFF.md. The original poincare_4d_topological remains incomplete; the terminal proved here is conditional.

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
