# Actual locally finite family of proper curves

```lean
theorem exists_locallyFinite_proper_rays
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [LocallyCompactSpace M]
    [LocallyPathConnectedSpace M] [ConnectedSpace M] [NoncompactSpace M]
    {ι : Type*} [Countable ι] (p : ι → M)
    (hp : LocallyFinite (fun i => ({p i} : Set M))) :
    ∃ r : ι → C(Set.Ici (0 : ℝ), M),
      (∀ i, r i ⟨0, le_rfl⟩ = p i ∧ IsProperMap (r i)) ∧
      LocallyFinite (fun i => Set.range (r i))
```

Initial bounded falsification: several ends cause no obstruction (positive/negative ends of ℝ can be chosen independently). Finite dead ends of unbounded depth are also harmless: deleting each finite graph barrier leaves only finitely many finite components, and their total vertices are finite. Local finiteness of starting points excludes all but finitely many starts from this bad set. A single global end would be wrong for this task; each start must be allowed its own end. No counterexample has been established.

Actual dependency plan: reuse the existing original-space precompact path connected cover, overlap graph, path realization and compact-exhaustion concatenation method from frozen ProperRay.lean. Native finite inverse-system/eventual-range results extend ANY infinite complement component to a coherent graph end. This new producer is the decisive step. For each start choose the first finite bad layer containing its cover vertex. Its preceding good layer supplies an entire proper curve outside that original compact level. Bounded layer heights have finitely many starting indices, yielding local finiteness of the whole range family. Every whole path segment, rather than only its vertices, is controlled.

Immediate consumer is Lashof printed pp307–309: simultaneous continuous escape paths before the distinct new geometric tasks of choosing tame/disjoint rays and tubes. Concrete nonempty test: ℝ, p_n=n, r_n(t)=n+t; the actual general producer should also instantiate ℝ. No global smooth structure, chart or tube premise is added.
