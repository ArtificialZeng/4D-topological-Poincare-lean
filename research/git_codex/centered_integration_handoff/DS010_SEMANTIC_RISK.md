# DS010: finite original points and anchor in a precompact Euclidean open cell

Read-only source-level assessment: **the DS005 inputs suffice for the proposed finite induction; no extra engulfing/connectivity certificate or target-in-old-cell premise is needed.** This is a proof plan, not a newly kernel-checked theorem. No code or tests were run.

A precise useful target is:

```lean
-- Suggested statement only; not claimed formalized here.
{M : Type*} [MetricSpace M]
[ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [ContractibleSpace M]
(a : M) (q : Fin n → M) :
∃ u : EuclideanSpace ℝ (Fin 4) → M,
  IsOpenEmbedding u ∧ u 0 = a ∧
  Set.range q ⊆ Set.range u ∧ IsCompact (closure (Set.range u))
```

The anchor is an **original point**, not a supplied chart or a premise that the desired points already lie in one cell. Empty `Fin 0` and repeated q-values must work. No injectivity of `q` is required. An explicit `a` supplies a point for the initial chart and keeps the zero-parameter case concrete. The existing `ContractibleSpace` definition itself is a homotopy equivalence to Unit, whose inverse also yields a point; chartedness alone would not provide one for an empty space.

## Exact DS005 consumer and finite invariant

I read all of the frozen DS005 and Assembly source. DS005 lines 21–36 gives an actual global `H : M ≃ₜ M` from:

- a current original open embedding `u : E4 → M`;
- any independently constructed original open embedding `j : E4 → M`;
- compact `B ⊆ range u`;
- an actual finite simplicial complex K with every face cardinal ≤ 2.

It returns fixation of all B, `j '' K.space ⊆ H '' range u`, and compact moved closure. The public proof supplies the relative Newman input; Assembly actually produces the enclosing core from contractibility. These are not additional caller assumptions. It does **not** require `j` or its target points to lie in the old cell.

Start from `exists_point_chart a`, whose accepted primitive proof at lines 201–217 constructs a full E4 open embedding u₀ with u₀(0)=a using `chartAt` and `univBall`. At stage i let B be `{a}` together with the finitely many original points already processed. B is finite, hence compact; the induction invariant supplies B ⊆ range uᵢ.

For the next **same original** qᵢ, construct `j` by `exists_point_chart qᵢ`, so j(0)=qᵢ. Use the already actual finite edge K containing 0 (the `edgeComplexAt`/`left_mem_edgeComplexAt_space` API used by the frozen centered producer). This gives the required finite/dimension data rather than assuming arbitrary K/hmem. The second vertex is chosen distinct in E4; q-values need not be distinct.

Apply DS005 and set **uᵢ₊₁ = H ∘ uᵢ**, not H⁻¹ ∘ uᵢ. Then qᵢ belongs to its range. If b∈B, choose uᵢ(x)=b; since H fixes b, uᵢ₊₁(x)=b. Thus every original previous point and the original anchor persist, and uᵢ₊₁(0)=a. Composing two actual open embeddings preserves the whole-domain open embedding. No global inverse of uᵢ is assumed. `OneStep.lean:21–44` confirms exactly this DS005 orientation in the accepted ray-chart application, although the finite-cell construction does not need to take a supplied ray chart as input.

## Precompact final cell

After the finite induction, choose one E4 preimage of each original qᵢ under the final u, and retain 0 for a. A finite set of Euclidean preimages is bounded. Choose **R>0** with all those preimages strictly inside ball(0,R), and precompose u with the actual `OpenPartialHomeomorph.univBall 0 R`.

The existing API in `Mathlib/Analysis/Normed/Module/Ball/Homeomorph.lean` supplies whole source, target ball(0,R), and zero mapped to zero (lines 125–145). The resulting map is still defined on all E4, is an open embedding, contains every original selected point, and maps 0 to a. Its range lies in u''closedBall(0,R). That latter set is compact, and closed in the Hausdorff M supplied by the metric. Hence closure of the new range is a closed subset of that compact set and is compact.

Do not assume u is proper, onto M, or that continuous maps commute with closure. The compact closed-ball container supplies the needed closure inclusion. Shrinking only at the end avoids accidentally losing protected original points; if one shrinks earlier the finite-preimage containment must be re-established each time.

## Assumptions and remaining boundary

DS005 requires the actual compatible metric and E4 charted topology on the same M, together with contractibility. A more topological interface may take `[TopologicalSpace M] [MetrizableSpace M]` and use `TopologicalSpace.metrizableSpaceMetric M`; it must preserve the original topology/charted structure, as the centered producer does. It may not insert an arbitrary unrelated metric. A general T2 charted manifold without metrizability/contractibility is not justified by this DS005 route.

The nonempty test case is M=E4 with a=0 and any finite q, including no q-values; a sufficiently large model ball is already a direct witness. For the original puncture application, metrizability and contractibility of that literal puncture remain explicit hypotheses unless separately produced.

This target is finite spatial containment only. It does not produce pairwise disjoint tubes, a locally finite infinite ray family, countable exhaustion compatibility, prescribed corridor support, S2, or a homeomorphism of the full original manifold with E4. Those must not be inferred from the finite induction.
