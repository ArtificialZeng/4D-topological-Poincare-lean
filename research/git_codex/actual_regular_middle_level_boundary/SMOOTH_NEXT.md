# Precise remaining smooth consumer

The topological boundary checkpoint proves the literal original point set
and charts; it does not certify smoothness of the current topological-only
witness choice. The next genuine producer, with the SAME original inputs,
should prove:

```lean
∃ cs : ChartedSpace (EuclideanHalfSpace 4) (FullLevel U g c),
  letI := cs
  IsManifold (𝓡∂ 4) ∞ (FullLevel U g c) ∧
  ContMDiff (𝓡∂ 4) nativeModel ∞
    (Subtype.val : FullLevel U g c → CappedCylinder (U : Set P)) ∧
  ∀ w : FullLevel U g c,
    (𝓡∂ 4).IsBoundaryPoint w ↔
      w.val ∈ range (bottom (U : Set P)) ∪ range (top (U : Set P))
```

The inputs remain exactly arbitrary native C∞ g plus original interior,
bottom-restriction and top-restriction regularity on g=c. No compatible
atlas, target chart, extension, immersion or desired smooth transition
certificate may become an external input.

Required formal bridge: select local chart DATA retaining the produced
ambient extension, depth-preserving pair coordinates and the actual native
product germ, then prove smooth native inclusion and smooth overlap maps.
`HalfSpaceSlice` already proves smooth inverse/inclusion/universal-property
facts for a selected genuine ambient slice. These must be transported
through the actual native positive-half product map (whose real-height
inverse lands in the ORIGINAL unitInterval). The coordinate value and
physical depth equations are already proved here. The interior side must
reuse frozen 17c3 smooth interior atlas/inclusion.

Do not try to prove that arbitrary topological charts preserving the
boundary are C∞: the current topological-only existence type does not
assert that. A stronger choice carrying the real slice construction is
needed. No point-set or topology replacement is justified.
