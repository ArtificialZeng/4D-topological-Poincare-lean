# Actual finite linear plumbing stages are topological four-manifolds

`FiniteTowerAtlas.lean` proves a complete four-dimensional half-space atlas
on **every stage of the canonical actual finite linear signed tower**.
The existing recursive spaces `FiniteActualTower.Linear.Stage sign n` and
their quotient topologies are unchanged. No tower structure with a manifold
or coverage field is introduced.

The final namespace is `Poincare4D.FiniteActualTower.Atlas`. For arbitrary
`sign : ℕ → Bool` and every `n : ℕ`, it provides:

```
exists_chart sign n x :
  ∃ e : OpenPartialHomeomorph (Linear.Stage sign n)
      (EuclideanHalfSpace 4), x ∈ e.source

chartedSpace sign n :
  ChartedSpace (EuclideanHalfSpace 4) (Linear.Stage sign n)

secondCountableSpace sign n :
  SecondCountableTopology (Linear.Stage sign n)

isManifold_zero sign n :
  letI := chartedSpace sign n
  IsManifold (𝓡∂ 4) 0 (Linear.Stage sign n)
```

The chart coverage is a genuine induction on the existing ordinary-adjunction
recursion. Stage zero uses the already proved complete compact-plumbing atlas.
For the successor, `OpenChild` supplies an actual open part of the last
plumbing block: its complement of the incoming outer mark. Its last-child
inclusion into the existing stage is an actual open embedding, and the
entire next protected attaching map factors through this open part.

The proved `OpenAdjunctionAtlasTransfer` comparison then uses the same actual
open parent piece in two ordinary adjunctions: the already charted two-block
attachment and the actual next stage. Both comparison maps are derived open
embeddings. Thus the entire new child, including interior seams and all
attaching solid-torus edges, receives genuine charts from the concrete
two-block model. Every remaining old-parent point is in the open complement
of the actual attaching-map image and receives its induction chart through
the actual open quotient branch. The generic quotient-representative proof
establishes that these cases cover every successor point.

All primitive inputs to that comparison are discharged by existing proofs:
outer-mark and attaching-map injectivity, closedness of the actual stage
attaching image, the two actual open parent embeddings, and their exact
marked-map coherence. The old-parent coverage is precisely the induction
hypothesis. Neither a chart on the successor nor its coverage is an input.
No homotopy equivalence is used as a chart or as a topological inverse.

Only after this induction is proved does `chosenChart` select charts and
define the atlas. Existing actual compactness implies sigma compactness,
which together with the constructed atlas yields second countability.
The resulting manifold regularity is **C⁰**; no positive differentiability
or smooth corner rounding is asserted.

This covers finite **linear, single-kink** actual plumbing stages for both
signs at every stage. It does not provide required zero framing, generalized
branching handles, an open-embedding infinite system, or an infinite-stage
Casson-handle manifold. It does not claim the final Poincaré theorem.

All previously frozen main and research sources remain unchanged. Run
`python3 verify.py` to compile the source under official Lean 4.35.0, query
every explicit public declaration's axioms, and compare recursively resolved
source-dependency hashes. Evidence is in `evidence/verification.json` and the
associated logs/manifests. The gate accepts only `propext`, `Classical.choice`,
and `Quot.sound`, with no `sorryAx` or compiler diagnostics.
