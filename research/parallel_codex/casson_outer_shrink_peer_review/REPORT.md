# Independent review: actual ambient shrink of the full retained outer torus

Semantic conclusion: **PASS, with the precise scope below**. The independent fresh-kernel/public-axiom gate is recorded separately in `evidence/verification.json`; final numerical results are appended after completion. No author source, author object, canonical/reference file, or shared cache was modified. No further agent was used.

## Reading and frozen scope

I read all four frozen proof sources, every public declaration, and all 14 private helpers: `OuterTorusThickening.lean` (133 lines), `OuterTorusInterior.lean` (78), `ActualOuterShrink.lean` (89), and `OuterShrinkNeighborhood.lean` (68), totaling **368 lines, 20 public declarations**. The current source hashes exactly match the author's `source-freeze.json` and successful final author audit. `REVIEW_FREEZE.json` records this independent input snapshot.

I also read the relevant actual old interfaces and their proofs: A7 `FiniteOuterDiskRead` and its `finiteOuter` definition/whole original mark formula; `PageChartFromCoordinates.openEmbedding` (actual invariance of domain into S3); the original `ExplicitProtectedTube.tube_avoids_collar`; `GeneratorRadiusChange.normalHomeomorph` and its inner/outer formulas; and `DifferentialGeometry.Topology.Homeomorph.ExtensionByIdentity` through the complete closed-embedding extension theorem. These checks concern the actual maps used, not only theorem names or the new sources' comments.

The frozen SHA256s are:

* `OuterTorusThickening.lean`: `1911ab7535777042c288ad1fdfbda33e4ff3ac5ded11afe531ededd8cbda507d`.
* `OuterTorusInterior.lean`: `9843623395d1a8541170e1cc1e898a56c87f2020aeba2cdb75f5c5c43f5aead1`.
* `ActualOuterShrink.lean`: `6f1e39f8b330b54f7769081d14a93f3da02ea0bd7e9efd898f0ea4df6ef5f7b6`.
* `OuterShrinkNeighborhood.lean`: `9b1a7b4ba3b424651c9e7f4b775da1e6811691141928141160ed2b6a8f18a9e0`.

## What is genuinely constructed

Write `r0 = GlobalSelfPlumbing.normalRadius`, the existing positive constant, and `T = Round7FiniteOuterDiskRead.finiteOuter sign`. These theorems concern the actual finite single-kink `sign : Fin 1 → Bool`, its SAME cancelled S3, and the complete original retained closed outer torus. They do not assert a result for arbitrary independently specified tori or arbitrary kink counts.

`OuterTorusThickening` defines a literal larger source `sphere(0:Plane)3 × closedBall(0:Plane)(2*r0)`. For normal value w it uses `m=max(r0,norm w)`, original normal `(r0/m) • w`, and original outer-collar time `m−r0`. The denominator is genuinely positive at every w, including zero. The actual time lies in the original interval. Joint continuity is proved for these formulas across the original rim `norm w=r0`.

Crucially, injectivity of `thickParameters` is proved: its time recovers m, its unchanged longitude recovers z, and its scaled normal then recovers w by a nonzero scalar. This does not assume folding the normal alone is injective. The boundary proof handles ALL normal values: within the original radius the time is zero and the base has norm 3; outside it the folded normal has norm exactly r0. Either excludes the original ambient interior. The complete old protected tube avoids the entire collar, so the new point really lies in the uncut boundary. Composing the actual collar embedding and the actual old `sphereParent` embedding yields a closed embedding `thickOuter` into the SAME S3. `thickOuter_original` identifies it pointwise with T on EVERY original closed normal parameter, including its rim.

`OuterTorusInterior` constructs honest open E3 cylinders with longitude in `(a−1,a+1)` and normal norm `<2*r0`. The angular map is injective on the whole interval (its length is below one period), and the two normal coordinates recover the full complex normal. The actual invariance-of-domain lemma therefore proves the image of each cylinder is ambient-open in S3. Every strict normal point is in such an image. Thus any image-frontier point must have normal norm exactly `2*r0`; only this implication is needed. Neither ambient interior nor the frontier formula is supplied as an input.

`ActualOuterShrink.exists_actual_outer_shrink` takes only `0<k≤1`. The old whole-plane radial homeomorphism is k-scaling on the ENTIRE original radius-r0 ball and identity at normal norm at least `3*r0/2`. The new proof establishes that it preserves the larger closed radius-2r0 ball in BOTH directions; the inverse argument uses the true inverse and exterior fixation, not an unproved radial-surjectivity assertion. Its product with the identity longitude is therefore a homeomorphism of the entire enlarged source. The proven frontier implication makes it pointwise fixed at every actual ambient image-frontier point. The old closed-embedding identity-extension theorem then produces a genuine `H : S3 ≃ₜ S3`, with

```
∀p : OuterTorus, H(T p) = T(p.1, k • p.2)
∀x ∉ interior(range(thickOuter sign)), H x = x.
```

Every original normal-disk parameter is included, and the sign/normal phase has not been dropped or twisted. The identity-extension proof constructs the homeomorphism and its continuous inverse by gluing on a closed set and the closure of its complement. There is no assumed ambient homeomorphism, bicollar, or pair-equivalence premise here.

`OuterShrinkNeighborhood.exists_scaled_outer_in_open` starts with an ACTUAL open subset V of the same S3 containing the original center circle. The compact longitude circle and singleton zero-normal section lie in the preimage of V. The tube lemma gives a single normal neighborhood, and the proof explicitly selects `k=min(1,epsilon/(2*r0))>0`. The strict margin shows EVERY k-scaled original closed normal lies in it. Finally `exists_actual_outer_shrink_into_open` uses the SAME H from the preceding theorem; it provides containment of `H '' range T` in V, pointwise fixation of the entire original center circle, and the same exterior fixation. This is not only an abstract smaller parametrized torus.

## Honest limits

The contract assumes an open V containing the center circle; it does not construct a global normal neighborhood of the spanning disk. The result is an actual supported ambient homeomorphism, not an asserted ambient isotopy or a smooth diffeomorphism. It need not fix the spanning disk pointwise. No orientation-preservation or framing classification is inferred from scalar normal behavior alone. Placing a whole retained torus in a disk neighborhood does not by itself identify its complete marking with a prescribed standard solid torus.

This batch proves neither a coherent global disk normal product/bicollar, locally flat disk unknotting, the complete corrected marked pair, zero framing, Casson-handle standardness, DET, a proper five-dimensional product, nor the original Poincare theorem. It does not use any of these conclusions as a hypothesis. Its stated prerequisites and limits in the author's HANDOFF are accurate.

## Independent verification method

The new `verify.py` resolves the four actual frozen author source files read-only, compiles them in dependency order into a NEW EMPTY `evidence/objects`, and rejects both author preliminary and author final target-object directories (also any same-module fallback). Existing accepted A7 review objects are used for the four A7 modules actually imported. All remaining old header/object/artifact selections must agree exactly with that independent A7 review's recorded provenance; no old library is rebuilt or silently counted as newly reviewed.

The gate independently parses the source declarations and checks the compiled module inventory for extra public declarations, then queries every compiled public declaration. It includes implicit Init and tracks the actual recursive source headers, selected old objects and sidecars, relevant package/project configurations, exact old-review evidence, tool binary, verifier, and frozen input documents before/after. Successful kernel compilation is reported as mechanical evidence in addition to the complete mathematical statement/proof review above.

## Final independent result

**FINAL PASS.** Official Lean 4.35.0 fresh session **72112** completed exit **0**. All **4** complete proof sources have empty logs and zero warnings. The independent compiled census contains exactly **20** public declarations and no extra generated public item; all **20** queries depend exactly on `propext`, `Classical.choice`, `Quot.sound`. All **14** private helpers are compiled in the complete sources. Per-declaration axiom results are additionally recorded in `evidence/axioms-by-declaration.json`.

The actual recursive import closure contains **6293** source headers including Init and **6289** reused old module objects. The four directly selected accepted A7 modules are `ActualUncutBoundary`, `FiniteOuterDiskRead`, `OuterBoundaryHalfPlane`, and `PageChartFromCoordinates`. Detailed old research provenance is in `evidence/cache-reuse.json`; the selected directories were:

* `research/parallel_codex/casson_cap_round6_peer_review`: 4 objects.
* `research/parallel_codex/casson_page_round7_peer_review`: 4 objects.
* `research/parallel_codex/older_compression_peer_review`: 51 objects.

Of the 51 objects selected under the older-compression review directory, 39 are the previously independently compiled/reviewed source chain and 12 are its exact inherited frozen prerequisite aliases, not newly independent source reviews. Thus the selected accepted research chain is 39 + 4 A6 + 4 A7, with the separate 12-source inherited whitelist.

All **54772** tracked source/cache-sidecar/configuration/toolchain/control hashes are unchanged. Every author new-target object fallback is excluded. Author source hashes are still identical to the four frozen SHAs above. Old dependencies are explicitly reused, not freshly re-proved by this gate; the exact inherited old-prerequisite status remains the accepted A7 provenance's status.

Deliverables: this REPORT, `REVIEW_FREEZE.json`, independent `verify.py`, and `evidence/{verification.json,environment.json,resolved-real-headers.json,cache-reuse.json,declarations.json,compiled-declarations.json,AxiomAudit.lean,AxiomAudit.log,hashes-before.json,hashes-after.json,fresh-object-hashes.json,objects/}`. The reviewer found no required source change. No claim beyond the actual ambient-shrink contract is added.
