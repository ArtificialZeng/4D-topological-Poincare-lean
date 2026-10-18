# Actual formal whole-horn restriction lifting

For the original ambient tangent microbundles, original metrizable M and charted Q, a closed X⊆M, arbitrary K⊆M with X⊆K, every m≥0 and i:Fin(m+2):

```lean
(G : FormalGerm (LashofSimplexHornPair.horn m i) M Q K)
(b : FormalGerm (LashofSimplexHornPair.Simplex m) M Q X)
(hcompat : restrict hXK G = reparam b (hornInclusion m i))
⊢ ∃ F : FormalGerm (Simplex m) M Q K,
    reparam F (hornInclusion m i) = G ∧ restrict hXK F = b
```

No desired filler is an input. K need not be closed: use the actual G representative's open domain as the spatial base and X pulled back to that domain, which is closed. Canonical HornRepresentativeExtension produces the extension for the restricted **ambient** microbundle `pullback (tangentMicrobundle M) subtypeVal`; `pullbackCompositionHomeomorph` re-associates its actual nested total space with the original ambient family total. No replacement by tangentMicrobundle(domain) is permitted.

Canonical HornSpatial uses native StdSimplex, while the actual simplicial germ carrier uses coordinateSet; the native/coordinate pair is transported by the actual coordinateHomeomorph and its exact horn subtype restriction. Here m=0 is the one-simplex/two-vertex horn case, not the unrelated empty zero-simplex horn.

Use one original UniformlyAgree witness W and whole-section source S from equality in the actual quotient. Rebase to the G domain, invoke the actual canonical representative extension, and prove both terminal equalities using the produced source and values. Formal Kan assembly and finite face representatives are owned by other scopes.
