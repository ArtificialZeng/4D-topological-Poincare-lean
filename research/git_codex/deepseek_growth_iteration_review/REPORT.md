# DS006 iteration: bounded semantic review

The reviewed two-step and finite-stage statements do **not** express iterative enlargement: the identity homeomorphism satisfies every stated conclusion. The one-step Growth result remains genuine. P309 retains its one-step target conclusion but does not publicly identify its produced family with the grown tube or with prescribed original disks. The concrete fixed-second-vertex specialization is still absent at observed DeepSeek tip `6e33f4f293dfc464923e24c266280e0d22d8d48a`.

This is a nonauthor semantic review of the exact captured Git blobs, not a fresh Lean/kernel gate. No author source, cache, frozen evidence or Git state was changed. The reviewer authored ContractibleEnclosingCore; its distinct independent review is already recorded elsewhere. This review does not provide independent review of that core.

## Exact versions

| File | Commit | Lines | SHA-256 |
|---|---|---:|---|
| Twostep | fa00b524752b96688f9dfe8b65a9e5f65af00527 | 151 | 12a809e12f42a771f3be01f70dc568f5066b240cd014af8cf7846222a91c0115 |
| Stages | fbddde65a60a00ce4785b6dbed18c70054efccd4 | 137 | 7e4002c241354c449955bde73758e75b5dbbefa6ac0551c6defbc932a9863a95 |
| P309 | 9790e15720d27de037b6e240f7783b6e45d07947 | 43 | ef60c02e3498c0d01d7e45a8423eca7f7360d33b74f77b91797970d4cce3f674 |
| Nonvac at observed tip | 6e33f4f293dfc464923e24c266280e0d22d8d48a | 120 | 0e59d39e322c4947598862dba643444e5e13fd02ce0e0b38702d9d6d771191a5 |

Full theorem headers are in `EXACT_SIGNATURES.md`; complete blobs and reference hashes are in `captures/` and `SOURCE_CAPTURE.json`. AnchoredTubeGeometry at P309's commit is byte-identical to the previously reviewed 2438-line source, SHA `d14e663190bbd8806f51db0084d62218e8121c5f16bff2d68320315698e0db3a`.

## Identity witness for both iteration statements

Write `I(r) = r.F '' {q | 0 < q.1}`, `T(r) = r.tube` and `Aᵢ = (r.F ∘ e) '' Kᵢ.space`. The actual definition at AnchoredTubeGeometry:570 is the image of the closed halfspace, so `I(r) ⊆ T(r)`. The ambient-extension formula at line 2283 gives `T(r.ambientExtend id) = T(r)`.

Twostep's two headers (lines 19 and 75) assume `A₁ ⊆ C₂`, `A₂ ⊆ C₂`, `C₂ ⊆ C₁`, and `C₁ ⊆ I(r)`. Thus both targets already lie in `T(r)`. Choose `H = Homeomorph.refl M`: it fixes C₂, contains the image of the union of both complexes in its tube, and its moved-set closure is the empty compact set. This proves the claimed conclusions without either engulfing call, without contractibility, and without the finite-complex dimension or compactness assumptions. The theorem may be correct as stated; it does not discharge a new-target iteration obligation.

Stages:27 assumes `C(k+1) ⊆ C(k)`, `C 0 ⊆ I(r)`, and `A_k ⊆ C n` for every `k ≤ n`. Finite induction yields `C n ⊆ C 0`; consequently every target in `AllInTube` is already in the old tube. Again `H = refl` fixes C n and has empty compact moved closure. This includes n=0. The source has n+1 targets indexed 0 through n; its implementation's composition length does not strengthen the public statement.

## P309's exact scope

P309:21 returns H, a `RayTubeChartFamily M 3 Unit`, and a continuous time-dependent map Ψ. It retains original C-fixing, original K containment in the grown tube, and compact moved closure. Those are genuine Growth conclusions; this theorem as a whole does not have the above identity defect when K has a point outside the old tube.

The remaining outputs say Ψ starts at identity, every time slice is an open embedding, and its time-1 range misses the returned family's disks. No equality or inclusion links the returned family to the grown tube in the public conclusion. At line 36, `⟨F, Ψ, -, h0, hemb, hdisj⟩` discards the producer's `∀ i, (F.chart i).T ⊆ corridor i` fact (AnchoredTubeGeometry:810–825). Even that discarded inclusion is weaker than equality with the grown tube. The Unit family is newly chosen; there are no prescribed original disks in the theorem. Therefore it is a scoped existential consumer, not the original prescribed-family or countable-tube construction.

## One exact replacement producer

The new DS007 contract matches the necessary correction. Keep the same M, r, e, compact `C₀ ⊆ I(r)`, but allow **independent original** open embeddings `j₁,j₂ : E4 → M` and finite complexes K₁,K₂ with face cardinality at most 2. The required conclusion is:

```lean
∃ H : M ≃ₜ M,
  (∀ x ∈ C₀, H x = x) ∧
  (j₁ '' K₁.space ∪ j₂ '' K₂.space) ⊆
    (r.ambientExtend H).F '' {q : ℝ × E3 | 0 < q.1} ∧
  IsCompact (closure {x : M | H x ≠ x})
```

There must be no assumption that either target already lies in C₀ or the old tube, and no replacement of the second original j₂ by H₁∘j₂ in the conclusion.

1. Strengthen the one-step wrapper: DS005 already accepts arbitrary j and gives `j '' K.space ⊆ H '' range (expu r e)`. Preserve this exact conclusion. Growth:29 supplies `range (expu r e) = I(r)`, and the definition of ambientExtend gives `H '' I(r) = I(r.ambientExtend H)`. This supplies **new positive-image containment**, without weakening to the closed tube.
2. Apply it to original j₁,K₁ and C₀; write r₁ = r.ambientExtend H₁. Construct `C₁ := C₀ ∪ j₁ '' K₁.space`. C₀ remains in I(r₁) because H₁ fixes it; the first target lies there by the strengthened output. Hence C₁ ⊆ I(r₁).
3. Compactness is available directly from `DifferentialGeometry.Topology.Engulfing.isCompact_space_of_finite_faces K₁ hK₁`, then `.image hj₁.continuous`, then `hC₀.union`. The exact API is PiecewiseApproximation.lean:13–15, captured verbatim from reference commit `fd2f07fba4c6c102ba626c59153ad98da8f0d442`, whole-source SHA `abf4125c99c1d370a0d9797bb5894e6ad55a15b8f25878d9b9c941ec7630141b`. It needs finite faces; no extra target-containment premise is needed.
4. Apply the strengthened step to r₁, C₁ and **original** j₂,K₂. H₂ fixes C₁, so it preserves the first original target pointwise while the second original target enters I(r₁.ambientExtend H₂). Set H = H₁.trans H₂. It fixes C₀ and retains both original targets in the final positive image.
5. Reuse the valid finite-support estimate from Twostep: `moved(H₂ ∘ H₁) ⊆ moved(H₁) ∪ H₁⁻¹(moved(H₂))`. Closure, finite union and properness of H₁ give compact moved closure. This part of the old proof is useful independently of its weak target assumptions.

This is a concrete finite proof obligation with existing exact dependencies, not a claimed compiled result in this review.

## Concrete test and remaining limits

The latest Nonvac:91 still takes arbitrary v₁ and `hv : e.symm(-1,0) ≠ v₁`. Its SHA is unchanged from b3f010ee. Choose explicitly `v₀ := e.symm(-1,0)` and `v₁ := e.symm(-2,0)`. An equality would give -1=-2 after applying `(fun z => (e z).1)` and simplifying, so distinctness is an elementary discharged proof obligation. Its existing `edgeComplexAt` includes the whole two-vertex face (the abstract stdEdge contains every nonempty subset of Fin 2), has finite faces and card≤2. Taking j₁=r.F∘e makes r.F(-1,0) an actual first-target point outside the old tube by F-injectivity. The corrected theorem then forces H≠id. This retains legitimate arbitrary original r/e/C inputs and requires no new target-membership or distinctness premise. It tests actual overall growth; it does not assert that a predetermined second target must lie outside the intermediate tube.

The countable note at 6f29df5b correctly withholds a countable result, but its statement that the supports *nest* is not implied by any reviewed signature. Only individual compactness is supplied, with no nesting, disjointness or local finiteness. Its claim that the completed finite machinery already handles growth is overstated for Twostep/Stages. The later composition-attempt note at 6e33f4f2 is captured as a boundary record, not reviewed here as a new theorem.

The corrected finite result still supplies no exhaustion or escaping-support control, neighborhood stabilization of forward and inverse compositions, limit continuity/open-embedding/properness argument, specified-corridor support, preservation of a prescribed entire ray, monotonic inclusion of the whole old tube, initial arbitrary-manifold RegularRayChart, or disjoint countable family. A compact protected set need not contain a neighborhood. No countable/global tube construction, original prescribed p.309 family, smoothing theorem or Poincaré conclusion follows from this finite correction alone.
