# Exact proposed producer: compress original centers into one end

This is a mathematical consumer review and unimplemented target, not a new Lean theorem or acceptance claim.

The useful formal statement can be made directly on the SAME original puncture P with its compatible metric and E4 atlas:

```text
P has MetricSpace, ChartedSpace E4 P, ContractibleSpace P;
b : ι → P is injective;
LocallyFinite (fun i => {b i});
E : Set P is nonempty and open;
{i | b i ∉ E} is finite.

Produce H : P ≃ₜ P with
  IsCompact (closure {x | H x ≠ x}),
  ∀ i, H (b i) ∈ E.
```

The construction below can additionally fix every original center already in E. This is a consequence to prove, not a premise about a desired H. If at least one original center is outside E, the displayed output implies H≠identity. There is no supplied Euclidean cell containing the bad centers, fitted finite configuration homeomorphism, or desired tube family.

For the original compact Hausdorff manifold M, removed point p, and an actual puncture chart end E, the finite-outside-E hypothesis follows from compactness of M and local finiteness in P. A smaller end E₀ with closure margin inside E can be chosen first; the same argument gives finitely many centers outside E₀. Compress into E₀ so the earlier pure-end cusp construction has its required inner-radius margin. The original project supplies a compatible metric and the induced puncture atlas; the theorem must not change P's topology.

The first implementable missing producer is the finite-cell lemma:

```text
Given the same metric, E4-charted, contractible P,
a : P and a finite set S ⊂ P, produce j : E4 → P with
  IsOpenEmbedding j,
  S ∪ {a} ⊆ range j,
  IsCompact (closure (range j)).
```

It follows by finite singleton-target induction using DS005, then an actual bounded coordinate-ball restriction. It does not assert that arbitrary compact subsets lie in Euclidean cells. The accepted DS007 source package has one and two steps, not an already proved arbitrary-finite theorem; this induction must actually be implemented.

The next exact local bridge is a compactly supported Euclidean finite-configuration move. For injective a,b:Fin n→E4 with disjoint ranges, a finite protected set F disjoint from both, and R>0 containing both ranges in ball(0,R), produce h:E4≃ₜE4 satisfying h(aᵢ)=bᵢ, fixing F and fixing every point outside ball(0,R). In particular its moved closure is contained in compact closedBall(0,R). This is derived from actual AmbientPointMove on bounded balls minus finite sets, not from global manifold PL homogeneity.

These two missing compositions give the center-compression target above. They do not transport or contain already fixed whole omitted holes. The eventual full-family and original-hole compatibility proofs remain distinct.
