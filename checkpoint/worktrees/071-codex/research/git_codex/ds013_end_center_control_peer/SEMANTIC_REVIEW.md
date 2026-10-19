# DS013 exact mathematical and consumer review

Reviewed the complete 341-line `EndCenterControl.lean`, SHA `ae948aa61ff0511667edcc83c470cf2b997e40e1058e8a2826afd4c76f870a5b`, against the literal DS013 contract and the actual Mathlib compact/local-finiteness APIs. No semantic blocker was found in the stated elementary producer.

## Original compact complement and finite bad indices

`isCompact_complement_image_ball` uses the ORIGINAL compact Hausdorff M, ORIGINAL open embedding u:E4→M and positive r. The image u(ball(0,r)) is open and contains the original deleted point u0. Its complement in M is therefore a closed compact set disjoint from u0. The proof identifies this complement exactly as the image under subtype inclusion of the stated subset of the ORIGINAL puncture, and transfers compactness through that embedding. It does not claim arbitrary closed subsets of the noncompact puncture are compact, and does not assume u is proper.

`finite_bad_centers` applies `LocallyFinite.finite_nonempty_inter_compact` to the ORIGINAL indexed singleton family in that same puncture. Every bad index has its original f i as a witness of intersection with the compact complement. Consequently the actual set of bad indices is finite, not merely the set of their values. The omission of an injectivity premise in this particular theorem is expressly allowed by the contract; the stronger coordinate terminal retains f-injectivity.

## Actual coordinates and threshold finiteness

`exists_lift_coordinates` takes original u, original injective f with singleton LF, positive R and the literal assumption that every f i lies in u(ball(0,R)). It does not take q, its LF, threshold finiteness, a homeomorphism, properness or Newman data as input.

The proof chooses an actual preimage x i from the original bounded-end membership. It is nonzero because f i is in the original puncture; u(x i)=u0 would contradict that membership. Thus q i is the actual nonzero coordinate x i. The exact subtype equation `punctureMap u hu (q i) = f i` retains the original center and index. Injectivity of f implies injectivity of q, and the chosen preimage lies in the original R-ball, giving the strict norm bound.

The locally defined punctureMap is continuous and injective directly from u. Its preimage of each original singleton {f i} is proved to be exactly {q i}. The existing theorem that continuous preimages of an LF family are LF then proves q's singleton family locally finite in P0=E4\{0}. No inverse-properness assumption or extension of LF across deleted zero is used.

For every ε>0, the closed Euclidean annulus ε≤norm≤R is compact by finite-dimensional closed-ball compactness and closedness of norm inequalities. It misses zero because ε>0, so it is also a compact subset of P0. Every q-index with norm≥ε meets this compact annulus, by the already proved strict upper bound. Applying compact/LF finiteness to q therefore proves finiteness of the actual positive-norm superlevel index set. This remains valid when ε>R (the annulus is empty); no additional ordering assumption is introduced.

The unused positive-R proof binder is a linter warning, not an unproved step. The terminal keeps the requested assumption and all outputs. Compactness of the ambient M is needed for the first compact-complement theorem; it is harmless extra context in the coordinate terminal. No theorem uses a false claim that the open chart itself is globally proper.

## Concrete calibration and index boundary

The `Fin 2` calibration is explicitly relative to ANY original u satisfying the input assumptions. It constructs actual f values u(0.5e0) and u(2e0), proves their nonzero/distinct status through u's injectivity, proves index1 genuinely outside u(ball0,1), and places both in u(ball0,3). It then invokes the coordinate terminal and identifies the returned coordinates exactly as 0.5e0 and 2e0. Thus the bad-index result is tested on a nonempty bad set, not only an empty-case wrapper. This is a chart-parametric fixture; it does not independently construct a compact-manifold chart, which the contract does not require.

The `Empty` theorem invokes the same generic finite-bad and coordinate terminals, retaining all coordinate clauses. All indices in the main theorems remain arbitrary Type*, without Countable/Infinite/Nonempty restrictions. The two points happen to share a positive radial direction, which is allowed here: distinct radial directions are a separate later ambient-radialization obligation, not an output of DS013.

## Review boundary and provenance qualification

This reviewer previously drafted the precise DS013 task specification and proof route, but did not author the Lean source. This is a scoped proof-nonauthor semantic/kernel review, not a claim of independent discovery or a native opposite-owner/human-expert seal. DeepSeek retains proof credit; Codex root's two reported administrative commits do not change that attribution.

The historical author FINAL's evidence-index hash predates appended prior-attempt index rows. Root's ROOT_INTAKE explicitly records the current index hash. This review preserves the historical mismatch, separately pins the current complete author state and verifies every current index row plus the source, successful receipt and retained large ledgers. It does not falsely claim every historical manifest field matches. Independent source/native checking is based on the accepted frozen centered bank and the newly compiled peer target, not on trusting the author PASS label.

The result supplies finite exceptional original centers and actual bounded original-end coordinates after an appropriate center-containment hypothesis is established. It does not move the exceptional centers, radialize them, produce any tube family, fit whole original holes, prove omission or complete S2/the original theorem.
