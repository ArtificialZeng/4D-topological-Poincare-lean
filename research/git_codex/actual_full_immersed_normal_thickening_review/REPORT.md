# Scoped assembly review — PASS: actual free native immersed normal thickening

Reviewed author packet: `codex-4/research/git_codex/actual_immersed_normal_thickening`, author commit supplied by root `3f6fa763aeb746b88bf6b24b5daad5bc221cb805`. No Git was invoked by this reviewer. This review concerns its assembled full generic and original A/D raw contracts, not the original Freedman theorem.

## Verdict and exact statements

**PASS** for `Poincare4D.ActualImmersedNormalThickening.actualImmersedNormalThickeningFinal` and `originalImmersedNormalThickeningFinal` in their literal declared scope. I found no missing mathematical premise, change of disk/working space, success certificate substituted for a producer, or circular proof dependency in this assembly.

The generic target in `source/ImmersedNormalThickeningTarget.lean` has exactly a T2 native halfspace-four smooth manifold X, the SAME globally smooth d:ℂ→X, compact S, ContractibleSpace S, and actual derivative-rank/native-interior assumptions ONLY on S. It outputs an open Ω containing S, genuine smooth native tangent sections with a basis of the LITERAL quotient `TangentSpace JFour (d z) ⧸ range(mfderiv d z)`, a positive radius and actual H:ℂ×ℂ→X. H is jointly native smooth on Ω×ball(0,ρ), equals d on the zero section, has the specified complete block differential there, and has injective native derivative on the entire product.

The target does not assert global injectivity, global embedding, or prescribed boundary framing. Calling this a free immersed normal thickening is accurate; a packaged local inverse is not exported.

## Interface audit

| Interface | Verdict | Actual reason |
| --- | --- | --- |
| Raw rank/interior/contractible data → free smooth quotient-frame | PASS, supplier consumed | PointwiseNormalJetCore consumes the already sealed actualSmoothNormalFrameTarget_holds; no frame is a generic raw argument. NativeNormalBlock uses the literal derivative quotient. |
| Quotient basis → full real continuous-linear block equivalence | PASS | NormalBlockEquivalence proves injectivity and surjectivity of A(a)+N(w) via the actual quotient basis, then derives continuity from finite dimensionality. The horizontal and vertical columns are not merely abstract coordinate dimensions. |
| Raw disk → finite chart/φ/q atlas | PASS | SubordinateNativeAtlasCore builds native immersion charts from actual rank and interiority, takes a finite quarter-radius cover of S, an actual thickening, a genuine smooth partition, and q=1 near tsupport φ supported in half-radius compact sets. The empty-source branch is explicit. This atlas is output of a producer, not a raw success premise. |
| Supported native sections → jointly smooth parameters | PASS | SupportedNormalCoordinates uses the real tangent-map of each chart on the true open section/chart room; outside tsupport φ the coordinates are locally zero. JointNormalParameters proves smoothness in BOTH z and normal parameter. |
| Parameter-dependent previous maps → actual ordered finite chart motion | PASS | NativeChartMotionJet retains the old f derivative. SupportedChartMotionJet includes the inactive-chart case where motion is zero. FinitePatchParameterJet inducts on the SAME ordered fold, rather than differentiating only a fixed-z surrogate or replacing the family. |
| Actual finite family → qφ vertical jet, not φ² | PASS | weightedNormalParameters contains φ once; the master family uses q. WeightedNormalJet computes (-q)D⁻¹(-φDN)=qφN and uses q=1 whenever φ≠0 and sum φ=1. This is the derivative of the actual H. |
| Horizontal + vertical restrictions → actual FULL derivative | PASS | NativeProductJet uses global H(z,0)=d z for the horizontal restriction and the actual parameter jet for the vertical restriction, then linear additivity identifies the full derivative with the block equivalence. |
| Zero-section full rank → one open uniform product room | PASS | NativeFullRankRoom proves rank openness using inTangentCoordinates, native C1 derivative continuity and real source tangent-coordinate surjectivity. Compactness of S×{0} then supplies Ω and a single positive ρ by a tube lemma. No global boundaryless target or Euclidean model replacement is introduced. |
| Generic result → SAME original A/D packet | PASS | OriginalImmersedThickeningCore obtains the actual boundary-clean β once, derives contractibility of its literal source through E and sourceLensHomeomorph, applies generic thickening to THAT β, and repacks the SAME C/E/F/N/P/K/relative homotopy. It does not assume ContractibleSpace X or the final compact 4-manifold. |

## Original-source fidelity

The generic full target hash is unchanged at `92373c974e90ddd3a83c99ab6e63b6f379dd5678bd7bd2a4717307e43932c097`. The first unelaborated target attempt differs only by spaces around the product token ℂ×ℂ; the successful freeze precedes the first Core. The atlas and original A/D targets likewise froze before their producers. Both expanded full consumer bodies match the corresponding target bodies after whitespace normalization.

The original A/D result retains the literal closed lens source and SAME β, original boundary equations, NativeSelfTransverse, absence of triples, finite self-pairs and double-point images, actual involution and isolated packet P, self-pairs in the source interior, compact protected embedded collar K, and original relative homotopy. Its second existential H is the prior homotopy; the new normal-thickening H is separately scoped. No source collision between those two witnesses changes the statement.

ContractibleOriginalSource derives contractibility of `(planeCoordinates⁻¹' lens)` from the SAME E:Lens≃ₜClosedDisk and convexity of the closed disk. It does not infer smoothness from that homeomorphism, or transfer contractibility to X.

## Real verification evidence and a nonblocking warning caveat

I reused successful official Lean 4.35.0 receipts; I did NOT rerun Lean, the broad author verifier, or a whole dependency-bank hash. I independently checked current hashes for all 37 own source modules and their successful objects/source snapshots/logs/environment snapshots, all 60 preserved attempt receipts, exact 14 named supplier pins, frozen targets, raw consumers and the actual final audit source/log.

Final `AuditOriginalImmersedThickening-001`: exit 0, **ALL100 across 30 logical proof modules**, including 25 nonprivate generated declarations; there are zero private declarations. Its full source enumerates every owned declaration with exporting disabled, collects transitive axioms, rejects owned axioms/unsafe/partial/implementedBy, and checks prior/current gate modules contribute zero declarations. Only propext/Classical.choice/Quot.sound are accepted. The final gate itself has zero warnings. Its log SHA256 is `9e989ee807ae538c1ecccf44525ad2ae6928ef9ecb693a8d2ae9af0a5ccf67ca`.

**Do not report all module builds as zero-warning:** current successful module receipts contain 41 style warnings across 11 modules (unused quantified binder names and deprecated `ContinuousLinearMap.sum_apply`/`zero_apply` aliases). These are not sorry warnings, do not alter assumptions or proof validity, and do not block this mathematical PASS. They are recorded exactly in REVIEW.json. I did not mutate frozen sources merely to silence them.

All 23 failures, including one actual watchdog timeout, remain source/log-bound; no failed attempt is counted as a successful proof. The historical ALL40 packet is correctly marked partial: its archived report explicitly says the full target was OPEN. I verified its 188 archived manifest entries and preserved current source/object/build bytes. I intentionally did not independently rehash the unrelated 23,218-entry predecessor tree.

## Independence and honest limits

This reviewer did not author the current 30-module thickening assembly. I previously authored the upstream finite native patch-family supplier, so this is an independent review of the NEW assembled atlas/weighted native jet/full derivative/original A/D integration, not a fresh independent recertification of my own supplier proof or every imported smooth-normal-frame result. Exact supplier interfaces, pins and prior successful evidence are reused, with this limitation explicit.

No mathematical defect was found in the reviewed assembly. Prescribed Whitney boundary-frame agreement, relative twist/obstruction control, simultaneous disk disjointness, global thickening injectivity, local-double-point plumbing compatibility, Casson/DET, Whitney moves, marked 2/3 cancellation and full Poincaré remain outside this PASS. No human expert semantic endorsement of those larger goals is inferred from this review. No Git, model call, compiler run, foreign source edit or successor-worker operation was performed.
