# Actual finite collared-adjunction loop-map generation

This batch consumes genuine open height regions, their indexed open child stars, and the actual middle-cylinder coordinates. It proves that a continuous map out of the actual finite-family ordinary attachment kills every based fundamental group when its restrictions to the parent and to each individual child do so.

The proof sources are frozen in `source-freeze.json`:

- `SpanLoopTriviality.lean` — 5 public declarations: transfers triviality through the actual joint ambient homotopies, proves the binary actual Span theorem, and transfers the conclusion across an actual homeomorphism.
- `IndexedSpanLoopTriviality.lean` — 2 declarations: restricts whole-child triviality to the actual open leaf stars, then applies the independently checked finite-star van Kampen theorem. The actual intersection `U ∩ V_k` is path connected because it is homeomorphic to `A_k × MiddleTime`.
- `FiniteAdjunctionGroupGeneration.lean` — 6 declarations: derives actual outer-torus path connectivity, handles individual Sigma children, retains the explicit collar absorption, and proves `AdjunctionGroupGeneration.killsPi1_finiteMarkedAttachment`.

The final ordinary-attachment theorem takes arbitrary finite index type `ι : Type`, arbitrary path-connected parent `P : Type`, independently varying child kink counts, arbitrary continuous attaching maps, and `F : C(Space sign f,Y)`. Its only loop-map inputs are `KillsPi1 (F.comp parentInclusion)` and `∀ k, KillsPi1 (F.comp childInclusion k)`. It requires neither injectivity/disjointness of the parent attaching maps, nor path connectivity of the disjoint union of children. No homotopy equivalence of the trace leg is assumed.

The model-comparison child formula is **not** an identity on the ordinary unabsorbed child collar: the actual comparison sends mapping-cylinder-original `b` to `childrenInclusion (absorptionOriginal b)`. The proof first obtains whole-Sigma loop triviality from the individual restrictions and then precomposes by that actual absorption map. Consequently it does not need a nonexistent global connectedness or identity statement for the Sigma family.

The empty family is handled by the finite-star theorem's `Fin 0` case. Every actual outer torus and child block remains path connected even when that child's kink count is zero. The concrete ordinary consumer is stated in universe `Type`; this includes the actual finite and infinite-stage applications in this project. This batch does not itself prove stage-map triviality, simply connectedness of an infinite tower, Casson-handle standardness, framing, or the final 4D classification.

## Reproduction

From the repository root:

```
python3 research/finite_adjunction_group_generation_consumers/verify.py
```

The verifier uses the official local Lean 4.35.0 toolchain. It recursively resolves actual source-header imports, hashes the complete resolved closure and project configurations before and after, checks all frozen hashes, freshly builds all eight raw research dependencies into its own object directory before the three new sources, then queries every one of the 13 public declarations. The fresh object directory has priority over all package objects; author convenience `.olean` files are not used by this gate. Successful verification is recorded in `evidence/verification.json`, with full source diagnostics and `evidence/AxiomAudit.lean`.

Independent peer review is delegated to `geometry_replacement`; an author gate is not evidence of independent review.
