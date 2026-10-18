# Independent review: global relative proper Morse construction with corners

**FINAL PASS.** The single frozen source `proper_relative_global_morse/RelativeGlobalMorse.lean` was read in full: **195 actual lines**, both public theorems and all **3** private helpers. It was then independently rebuilt from a new empty object directory, with official Lean4.35.0, and all public declarations were inventoried and queried. No mathematical defect or necessary source change was found. An earlier progress message's 228-line count was a transcription error; this report uses the actual frozen file and its exact SHA below.

Frozen SHA256: `6023aef3b06eb01466d73f615211548b9688d285b42a43107760e2083f4d4123`. The independent gate is session **16766**, DONE exit **0**. No author source, frozen record, author object, shared cache, canonical or reference file was changed. No worker was spawned.

## Exact mathematical contract

Namespace `Poincare4D.RelativeGlobalMorse`. The actual assumptions are a finite-dimensional real normed model, an actual C∞ manifold-with-corners structure, T2, and sigma compactness of the carrier. There is NO Boundaryless hypothesis, no preconstructed sequence, and no presumed global Morse result.

1. `exists_global_relative_proper_morse` (line 90) takes a smooth native proper seed f and a closed set C whose INTERIOR contains EVERY non-interior point of the manifold. It assumes only that the seed's native critical points at INTERIOR points of C are nondegenerate. It constructs a single globally smooth proper g, uniformly within distance one of f, with every interior critical point natively nondegenerate, and with `g =ᶠ[nhds x] f` for EVERY x∈C. The output at C is genuine germ equality, stronger than equality of function values alone.
2. `exists_global_proper_morse_preserving_boundary` (line 171) replaces the supplied closed C by an ACTUAL open neighborhood N of the full native boundary on which the seed is Morse at interior points. It constructs its own closed protected set and returns an actual open O containing the complete boundary, with exact `EqOn g f O`, together with the same global smooth/proper/interior-Morse conclusions.

The initial near-boundary seed condition is still a meaningful explicit input. Neither declaration constructs arbitrary boundary Morse data or a global seed with product normal form. The author's HANDOFF accurately reserves that separate actual same-W producer and application.

## Compact correction region and protected critical points

At lines 45–49, the finite-stage state records all of: smoothness, native properness, Morse nondegeneracy at native interior points of the full ambient K_n, and seed germ equality at every point of C. It does not contain a future limit function or the desired final conclusion.

The true correction set at lines 58–66 is `K_(n+1) \ interior C`. It is compact: it is the intersection of compact K_(n+1) with the CLOSED complement of the open set interior C. Every point in it is a native interior point. Otherwise the given whole-boundary containment would put it in interior C, contradicting membership. This explicitly discharges B9's interior-only correction hypothesis; the proof does not supply a false Boundaryless instance for the ambient manifold.

The allowed support region is `(K_n ∪ C)ᶜ`, which is open because BOTH K_n and C are closed in the T2 manifold. A protected correction point lies in K_n or C. In the first case its Morse property comes from the previous finite stage. In the second it comes from the original seed and the previous stage's ACTUAL germ equality. The native critical derivative and chart Hessian are transported by the private locality proof, not by assuming equality of jets. This locality proof is invoked only with a proved native interior point; its inverse-chart continuity uses the actual chart-target neighborhood furnished by that interior condition, not global boundarylessness.

The B9 correction returns an OPEN fixed buffer containing all of K_n∪C. Lines 73–76 use that buffer and the previous germ to prove the new stage's seed germ at EACH point of C. This is why merely fixing the point values on C would have been insufficient. For K_(n+1) points inside interior C, the seed germ supplies Morse nondegeneracy; the other K_(n+1) points are in the actual compact correction set, where B9 supplies it. Thus every part of the new state is genuinely derived.

## Actual stationary globalization, including boundary points

The construction at lines 99–166 uses the full AMBIENT compact exhaustion, with an empty initial set. It does not use an exhaustion of the interior alone. A dependent Nat.rec constructs the sequence; the local compactness needed for its compact exhaustion is derived from the finite-dimensional model and actual charts. The caller does not provide any chosen sequence or limit.

Each step fixes K_n. Monotonicity and induction prove that every later f_m equals f_n on the WHOLE K_n. The actual final function is `g x = f_(K.find x) x`; the proof establishes equality g=f_n on all of K_n. Every ambient point, including a boundary/corner point, has some K_n in its neighborhood. Consequently g locally equals a genuine globally smooth finite stage, which proves its C∞ regularity even at the boundary. There is no unproved interchange of infinite derivatives or convergence claim.

At a native interior point the same local agreement transfers the appropriate finite-stage Morse property. At a protected point x∈C, it composes the final local agreement with that finite stage's seed germ. It never takes an infinite intersection of shrinking neighborhoods and calls it open. This also covers noncompact C and noncompact boundary.

The explicit summable estimate is `dist(f_n x,f x) ≤ 1/2 − (1/2)^(n+1)`. It applies at the actual finite index used to define g, producing a uniform bound. Native properness follows because preimages of compact real sets are closed and lie in the compact preimage of a radius-one enlargement under f. This is a whole-function properness statement, not just finite-stage properness or compactly supported individual corrections.

## The open-boundary consumer really constructs C

At lines 180–190, native boundary closedness and the actual open N are passed to `normal_exists_closure_subset`. The normal-space instance is legitimately derived from the declared hypotheses: finite-dimensional charts give local compactness; T2 gives regularity; sigma compactness gives Lindelof; a regular Lindelof space is normal. Relevant native proofs were checked in Mathlib `Topology/Compactness/Lindelof.lean` and `Topology/Separation/Regular.lean:510,600`.

The lemma gives an OPEN O with boundary⊆O and closure O⊆N. Set C=closure O. Then C is closed, every boundary point lies in its interior because O is an open neighborhood contained in C, and the seed Morse condition on C follows from closure O⊆N. Thus the proof does not add a desired closed collar/neighborhood certificate as an input. Applying the first theorem and evaluating the resulting germ on O gives the actual whole open-neighborhood equality. No compactness of the entire boundary is assumed.

## Independent mechanical verification and provenance

`evidence/verification.json` records fresh session **16766**:

* **1** full source, freshly compiled with **0** diagnostic bytes and **0** warnings;
* compiled module census exactly **2** public declarations, no hidden extra public declaration; all **2** axiom queries depend exactly on `propext`, `Classical.choice`, `Quot.sound`;
* all **3** private helpers included in whole-source compilation;
* **4581** recursively resolved actual source headers including implicit Init;
* **4580** selected reused old module objects, including **21** accepted independent B9 objects (its 19 library sources and two relevant generic sources);
* **41908** source/object-sidecar/configuration/toolchain/control hashes unchanged;
* no unresolved import, author target-object fallback, provisional B9 author object, forbidden proof token or source change.

`verify.py` rejects the target's author development and author final object directories and compiles the source into this review's NEW EMPTY `evidence/objects`. The actual old cache selections and artifacts must match the already accepted `proper_global_morse_peer_review` dependency records, and every selected research object is separately checked against its accepted independent source hash and successful whole-source output path. That earlier generic source itself is NOT an object dependency here; it supplies only an accepted dependency anchor. The basic stationary argument adapts the earlier source authored by this reviewer and independently checked by root; this review concerns root's NEW full relative/corners construction and does not count the earlier authored source as a newly independent review.

Detailed records are `REVIEW_FREEZE.json`, `evidence/{inventory.json,compiled-declarations.json,AxiomAudit.lean,AxiomAudit.log,axioms-by-declaration.json,resolved-header-sources.json,cache-provenance.json,accepted-research-provenance.json,hashes-before.json,hashes-after.json,fresh-object-hashes.json}`. This is fresh verification against explicit old caches, not a rebuild or new semantic certification of the entire prior library.

## Remaining scope

This is an actual generic global proper interior-Morse construction preserving the complete boundary seed. It does not itself construct the SAME actual W boundary-compatible seed or prove that its two end restrictions are Morse; those are separate genuine producers. It does not claim distinct critical values, a Morse/handle normal form, global handle exchange/cancellation, a proper product, compatible smoothing existence, Casson/DET or the original Poincare theorem. Subject to precisely the near-boundary input stated above, the generic result is complete.
