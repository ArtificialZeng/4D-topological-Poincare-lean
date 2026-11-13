# LEAD-CX-H1-HA0C — initial handoff

Owner: Codex, proof engineer under Claude. Date: 2026-11-14.
Status: PARTIAL; STOPPED with two analytic suppliers OPEN. HA0c and the original theorem are INCOMPLETE. See final checkpoint below.

Scope: only this task directory is writable. No network, sub-agents, installs, Git mutations, environment edits, or outside writes. Preserve all existing files.
Frozen consumer: Poincare4D.H1.Handle.handleNormalFormTarget U in H1HandleTargetR21.
Required inputs: CollarData and adapted TubeData. No extra assumptions accepted as a proof of the frozen target.

Next: inspect exact definitions and script contracts; write PLAN.md before Lean; freeze only justified intermediate statements, probe before official compile; update this handoff after each module. If the geometry is obstructed, record the exact source fields and a rigorous obstruction, preserve the target, and stop on an unresolved blocking condition.

Official attempts: none. Probe attempts this session: none. No new Lean declarations.

## HNFStatements checkpoint
Probe 004 exit 0; official HNFStatements-001 exit 0. Statement source hash is frozen in STATEMENT_FREEZE.sha256. Three suppliers are explicitly OPEN: hnf_signControlTarget U, hnf_coordinatesTarget, hnf_domainTarget. No final HA0c theorem. Next: algebra, derivative argument and conditional assembly.

## HNFAlgebra checkpoint
Probe 009 exit 0; official HNFAlgebra-001 exit 0. Proved HNFbase norm, sign and core identities; exact collar correction with both required band/time bounds explicit. No collar inverse or tube containment inferred. HA0c still OPEN.

## HNFImmersion checkpoint
Probe 008 exit 0; official HNFImmersion-001 exit 0. Proved derivative injectivity on a UniqueMDiffOn source from smooth map and a smooth left inverse on the full closed image. Tangent-space casts are retained correctly. No new geometric supplier. Next: conditional assembly and domain regularity.

## HNFAssembly checkpoint
Probe 015 exit 0; official HNFAssembly-001 exit 0. HNFmodel produces exact HandleModelR21 from per-site sign controls, coordinates, and domain regularity. handleNormalFormTarget_of_HNF has exactly the three frozen supplier predicates as explicit assumptions. The proof is conditional, not HA0c completion.

## HNFDomain checkpoint
Probe 018 exit 0; official HNFDomain-001 exit 0. hnf_domainTarget_holds is unconditional for all placements, 1<=k<=2. The strongest assembled theorem is handleNormalFormTarget_of_signControl_coordinates, with exactly hnf_signControlTarget U and hnf_coordinatesTarget remaining. No final unconditional theorem. Next: source-level sign seeds and explicit base diffeomorphism.

## HNFSiteFacts checkpoint
Probe 021 exit 0; official HNFSiteFacts-001 exit 0. Proved exact attaching-sphere characterization, strict core negativity, full adapted-slice level equality, and radial derivative transfer to the tube slice (explicit UniqueDiffWithinAt core-domain hypothesis on that auxiliary lemma). These are seeds, not the uniform annular estimate.

## HNFBase checkpoint
Probe 024 exit 0; official HNFBase-001 exit 0. Explicit base map (x/sqrt(1+norm(z)^2), delta*z) has a proved smooth two-sided inverse for delta nonzero. It does NOT fit into the thin sign-control tube without the remaining radial saturation.

## HNFSaturation checkpoint
Probe 027 exit 0; official HNFSaturation-001 exit 0. Proved smooth positive density, plateau and exact exponential tail, smooth primitive, positive derivative/strict monotonicity, identity for r<=1 and exact threshold-sign equivalence. The global upper bound and smooth radial inverse/coordinate package remain OPEN. HA0c is still conditional. Next: throwing audit and final blocked handoff.

## Final checkpoint — HNFAudit and STOP

Probe 029 exit 0; official HNFAudit-001 exit 0. All nine official modules exited 0 on attempt 001. Audit: 129 owned declarations, 29,906 endpoint-closure constants, 43,559 combined-closure constants; only Classical.choice, propext, Quot.sound. Frozen statement SHA unchanged; all source size limits and prohibited-token scan pass.

Item 1: construction route written and intermediate predicates officially frozen. Item 2: PARTIAL, not HA0c. Item 3: throwing audit and reports complete for the partial result. No unconditional handleNormalFormTarget_holds theorem exists in this package.

Strongest endpoint: Poincare4D.H1.Handle.handleNormalFormTarget_of_signControl_coordinates.
Its EXACT additional inputs are:
1. hA : Poincare4D.H1.Handle.hnf_signControlTarget U.
2. hQ : Poincare4D.H1.Handle.hnf_coordinatesTarget.
The model-domain regularity supplier has been proved and eliminated.

Blocking formal steps after splitting and proving seeds:
- For hA, obtain uniform annular radial derivative positivity and uniform negativity near the inner compact core from the actual tube's within-smoothness; integrate from the adapted attaching sphere. HNFcore_negative, HNFadapted_level and HNFcore_radial are available. Core-domain UniqueDiffWithinAt is still explicit in the auxiliary radial lemma.
- For hQ, complete the scalar primitive bound, radial smooth map and smooth inverse on its image, then the smallness/relative openness/face package. HNFBase proves the explicit smooth two-sided base inverse; HNFSaturation proves the positive smooth density and its strictly increasing smooth primitive with identity/sign properties. These do not yet construct HNFCoordinates.

Neither gap is asserted false, discharged by an axiom, or replaced by a weakened frozen target. No human input was requested. Stop as instructed rather than assert an unsupported final theorem. See REPORT.md for exact formulas, signatures, evidence and the audit probe correction; VERIFICATION.json and SOURCE_MANIFEST.json provide machine-readable bindings. No outside writes, Git mutations, environment edits, network or sub-agents. Original theorem INCOMPLETE.

## Continuation 2 — active sign-control supplier
Accepted prior partial commit: 95bdb06600, lead gate AcceptH1NormalFormPartial. Only hnf_signControlTarget is assigned here; another worker owns Euclidean compression. Exit-0 Lean modules and the frozen statements are immutable. New sign-control modules and HNFAudit2 will be added; probes precede official builds. No new official attempts yet.

### Continuation 2: HNFSignCompact
Probe 031 exit 0; official HNFSignCompact-001 exit 0. Relative compact-neighbourhood lemma HNFcompact_tube and positive-radius closed-ball unique differentiability proved. All earlier exit-0 modules unchanged.

### Continuation 2: HNFSignAnnulus
Probe 034 exit 0; official HNFSignAnnulus-001 exit 0. Uniform radial strict monotonicity proved for an arbitrary relative transverse domain with zero in it. The proof uses continuous within derivatives and compact sphere times zero; no ambient extension.

### Continuation 2: HNFSignScalar
Probe 037 exit 0; official HNFSignScalar-001 exit 0. Generic exact sign control proved from the annulus, adapted zero slices and compact inner-core strict negativity. No additional analytic supplier is assumed.

### Continuation 2: HNFSignTubeFacts
Probe 036 exit 0; official HNFSignTubeFacts-001 exit 0. Nonmixed domain identification, scalar smoothness and full-region radial derivative positivity proved from frozen tube/core fields. The previous auxiliary core-domain differentiability input is supplied by HNFball_uniqueDiff; no extra hypothesis remains.
