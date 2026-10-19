# Proper ray foundation for Lashof Section 2

The intended main theorem, with no ray, graph, cover, or escape assumption as input, is:

```lean
 theorem exists_proper_ray {M : Type*} [TopologicalSpace M]
     [T2Space M] [SecondCountableTopology M] [LocallyCompactSpace M]
     [LocallyPathConnectedSpace M] [ConnectedSpace M] [NoncompactSpace M]
     (p : M) :
     ∃ r : C(Set.Ici (0 : ℝ), M),
       r ⟨0, by simp⟩ = p ∧ IsProperMap r
```

The domain includes its initial endpoint. Properness is the actual Mathlib `IsProperMap`, in particular compact inverse images. The real line supplies a nonempty example. No differentiable structure or atlas is assumed. This is a continuous proper curve; injectivity, local flatness, disjointness from other curves, a normal tube, and omission isotopies are subsequent obligations.

The proof will choose an actual locally finite precompact open path connected cover using the native locally compact sigma compact refinement theorem. Its intersection graph is locally finite, connected, and infinite. A native finite inverse system gives a graph end. Removing exactly the finite set of cover pieces meeting each compact exhaustion level yields coherent connected components. Finite walks in these components realize paths outside that compact level; interval concatenation supplies the actual continuous proper curve. Choosing all this data is part of the producer, not an input certificate.

Source consumer: Lashof, Aarhus 1970, Section 2, printed pp. 307–309 (top dimensional omitted balls and curves running to infinity). The immediate intended downstream consumer is the absolute `X = ∅` / `π₀` source omission step used for S2. This theorem alone does not supply the locally flat disjoint tubes needed there, and does not establish Lashof B.

Actual dependencies to inspect/use: Mathlib `Topology.Connected.LocallyPathConnected`, `Topology.Compactness.Paracompact`, `Topology.Compactness.LocallyFinite`, `Combinatorics.SimpleGraph.Ends.Defs/Properties`, `Topology.Maps.Proper.CompactlyGenerated`; reference `DifferentialGeometry.Topology.PathConcatenation` (actual interval concatenation). Old objects are reused read only and will be bound to actual source/main hashes, without claiming a fresh rebuild or new historical acceptance.
