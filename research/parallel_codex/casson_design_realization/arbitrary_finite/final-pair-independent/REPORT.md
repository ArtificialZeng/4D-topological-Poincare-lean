# Independent review — actual arbitrary-finite marked pair

**FINAL PASS.** Root-authored `FiniteMarkedPair.lean`, SHA256 `0da0a41d32d163113b32c1ce3e09016023f2d9e44c3a2c8ad44c97849e517543`, was read completely and compiled afresh with official Lean 4.35.0. No mathematical or theorem-contract blocker was found. The source was not modified.

## Exact result

For every natural number `n` and every `sign : Fin n → Bool`, the final theorem constructs a homeomorphism from the literal original `CorrectedNext sign (fun _ => 0) (fun _ => Fin.elim0)` to the original-radius product closed disk bundle `CompactHandle n`. For **every** parameter of the original corrected outer solid torus, the image is exactly the same base and normal parameter. The statement has no arbitrary-n standardness, splitting, final homeomorphism, recognition, or framing certificate as an input.

The normal parameter ranges over the complete original closed normal disk, including zero and its rim. All mixed sign functions and `n=0` are included. The conclusion is topological; it does not assert a smooth diffeomorphism or an independent Kirby zero-framing certification.

## Complete semantic review

1. `localPair` uses the proved arbitrary-radius single-kink theorem at the **actual chosen finite generator radius**. It does not silently equate this radius with the one-kink model's chosen radius. `localPair_outer_raw` correctly derives the inverse normal twist on the raw outer torus from the corrected marking theorem.
2. `phaseDiskHomeomorph` is an actual homeomorphism on the full product disk bundle, using unit complex multiplication and its pointwise inverse. The base is unchanged and the normal norm is preserved. `hostRotation` and `blockCoordinates` therefore preserve the respective whole ranges and injectivity, with no target containment assumption.
3. `source_boundary_coordinates` checks the literal physical base rescalings: radius eight to three, then three to `7/4`, equals `(7/32)` on the original radius-eight parameter. The complete normal coordinate is unchanged at this stage.
4. `boundary_maps_agree` consumes the proved inner host phase formula. Its multiplication order and exponent direction are correct: the raw local inverse correction is multiplied by the phase extending the other factors over the entire block disk. A raw boundary is never incorrectly treated as fixed by the corrected one-kink pair.
5. `source_mixed_iff` transports the **full actual filled-quotient** collision classification into the original radius-eight torus parameters using a genuine outer-coordinate homeomorphism. `mapped_mixed_iff` proves both directions. In the difficult reverse direction, a target collision forces the local base onto the boundary; the genuine inverse local pair returns a raw source boundary point, and injectivity of the mapped host recovers its original host parameter. No absence of additional mixed fibers is assumed.
6. `projection_same_fibres` explicitly covers host/host, both host/block orders, same block, and different blocks. The latter uses the actual source and target disjointness theorems, not merely disjoint core curves. Both projections are proved continuous and surjective on the common compact host-plus-finite-family parameter space.
7. The complete imported `DifferentialGeometry.Topology.Quotient.SameFibers` source was read as well. Its homeomorphism follows from genuine compact-to-Hausdorff quotient maps and equality of their complete fibers. The new `finitePair` supplies these hypotheses by the preceding constructions; it is not a homeomorphism field or an existence wrapper.
8. `outerIn_host` identifies the original corrected marking in the same host. `finitePair_outer` then cancels the host exponent `-correction sign` against the original marking exponent `correction sign`, in `Circle` and hence in the actual complex normal coordinate. This proves identical **whole original parameters**, not just setwise equality of attaching ranges.

## Independent kernel and axiom evidence

The author FINAL PASS and exact source SHA were checked before starting this independent run. The new `final-pair-independent/objects` directory was empty. Neither the author's new `FiniteMarkedPair` object nor the development target directory was in the prerequisite path. The actual loader confirms the new module came from this independent directory.

Both independent stages terminated exit 0: complete source compilation emitted zero diagnostics; the native defining-module census checked **all 49 compiled constants**, including generated/internal declarations, with **31 public declarations**. All use only `propext`, `Classical.choice`, and `Quot.sound`. Two terminal `#print axioms` queries were also included. All 6,843 actual loaded module paths were recorded, including Init; the 14 directly tracked source, configuration, author-FINAL, and reused direct-source/object hashes remained fixed.

Evidence: `verification.json`, `runs.json`, `compiled-declarations.json`, `public-declarations.json`, `actual-loader.json`, `direct-reused-prerequisites.json`, and before/after hashes. This is the explicitly requested scoped fresh-one-source gate: it does not claim a whole prior-cache rebuild or a new audit of every transitive dependency.

## Independence and scope limits

The reviewer did **not** author `FiniteMarkedPair.lean`. The reviewer **did** author seven prerequisite modules: `FiniteMarkedPairBase`, `LocalizedKinkBlocks`, `LocalizedParentEmbedding`, `ParentBlockDecomposition`, `LocalizedFilledBlocks`, `FilledBlockDecomposition`, and `FiniteTargetGeometry`. Those are reused prerequisites and are expressly excluded from the new independent semantic conclusion here. The source-side six-module independent overlay, independently accepted phase/radius objects, target author object, and earlier accepted finite-pair overlay are identified in the environment and loader records.

This closes the explicit arbitrary-finite corrected marked-pair consumer. It does not certify an arbitrary geometric Casson handle, a coherent infinite Whitehead design, Theorem 5.1 reembedding, alpha/beta shrinkability, DET, recognition, or the original four-dimensional Poincare theorem. Nondegenerate branch intersections have not been replaced by singleton assumptions.
