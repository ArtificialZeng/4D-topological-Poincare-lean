# Actual original-data joint suspension producer

Owner: Codex proof-engineering subagent (not external Claude), `agent/codex`.
Exclusive scope: `research/git_codex/actual_joint_suspension_producer/`.

Proof and actual verification commit: `f814c71bcfe172c3ceda2db0bd968809c47c482b`.

## Actual terminal statement

`Poincare4D.ActualJointSuspensionProducer.exists_actual_joint_suspension`
takes ONLY the original common-critical-value input family:

- original P with Euclidean4 charted smooth structure (`IsManifold ∞`) and T2;
- original U, g, f₀, f₁, u/v and `F : JointFamily U g f₀ f₁ u v N`;
- regular original endpoints and actual `c ∈ allCriticalValues F`;
- positive requested size η;
- original native-C∞ g and compact original g sublevels;
- original baseline endpoint identities `g(bottom x)=f₀ x`, `g(top y)=f₁ y`.

Its actual output constructs ρ>0 with ρ≤η, original `A : JointRoundings F c ρ`,
the SAME `H := normalizedFamily A`, and ε exactly `A.b/200`, retaining:

1. joint native smoothness of H;
2. the actual terminal formula `H(x,1)=g(x)-c-A.b/4`;
3. compactness of the whole actual joint strip `K={|H|≤2ε,s∈[0,1]}`;
4. actual `S : GeneralComparisonSuspension U H ε`;
5. actual `HasProductCompleteSolutionFamily U S.Z` on the ORIGINAL W×ℝ.

## Inputs actually discharged

NO `SpatialFamilyField`, compact-strip certificate, SigmaCompactSpace instance,
local normalized field, chosen A, cutoffs, suspension or flow is an external
hypothesis. The theorem internally consumes the genuinely proved actual
spatial-field producer `e1131e0240fbbe96ced3b3ee3650b8923bd6acca`.
The sigma-compactness instance is obtained from the ORIGINAL compact g sublevels
using the proved Nat-sublevel covering, not assumed from another atlas.
The exact positive ε is derived from `A.positive`.

It then consumes native arbitrary-H suspension proof
`39473dcb0a9caabcc416fa978dd98cb584fa2866`, which supplies the actual dtH smoothness,
cutoffs, compact original end-tangent Z, level-rate cancellation and real native
ODE completeness. These existing proofs were not rewritten or rebuilt.
There is no added affine-H premise and the unrelated affine bookkeeping module
is not imported. The original P smooth structure remains explicit; it is NOT
silently discharged by the flow construction.

## Fidelity and verification

There is exactly ONE new mathematical source and ONE owned theorem. Its entire
actual type is printed by Audit.lean, so the absence of hidden input
certificates is directly inspectable. Official Lean4.35 `ActualJointSuspension-001` and `Audit-001` both return
exit0, zero warnings, with the single owned theorem depending only on the standard
three axioms. The owned audit rejects nonstandard/owned axioms and unsafe,
partial or implementedBy declarations. Successful receipts, source hashes and
actual axiom results appear in VERIFICATION.json/build. Exact imported source
hashes/commits are in dependency-sources.json. No existing source or architecture
was modified, and no full unchanged dependency bank was rebuilt.

## Next consumer and remaining scope

This connects original finite three-stratum F data to the true native compact
suspension and complete solution-family data required by endpoint transport.
The separate endpoint-transport task remains independently owned and is not
duplicated here. No original upper-sublevel comparison, relative deep-fixing,
proper product, handle cancellation, DET, smoothing or original Poincare
completion is claimed. No module completion percentage was changed.
