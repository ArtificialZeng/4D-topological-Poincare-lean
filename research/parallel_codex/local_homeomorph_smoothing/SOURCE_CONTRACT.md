# Local-homeomorphism smoothing source contract

Namespace: `PunctureSmoothing.LocalHomeomorphSmoothing`.

```lean
theorem exists_smooth_structure
    {E H N P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace N] [TopologicalSpace P]
    [ChartedSpace H N] (I : ModelWithCorners ℝ E H) [IsManifold I ∞ N]
    (f : P → N) (hf : IsLocalHomeomorph f) :
    ∃ c : ChartedSpace H P,
      letI : ChartedSpace H P := c
      IsManifold I ∞ P ∧ IsLocalDiffeomorph I I ∞ f
```

`exists_euclidean_smooth_structure f hf` specializes the target to a real normed vector space E with its standard smooth structure. It yields `ChartedSpace E P`, `IsManifold 𝓘(ℝ,E) ∞ P`, and the local-diffeomorphism property of the exact original f. In particular E can be the actual Euclidean4 and P the literal puncture subtype. No finite-dimensionality or completeness beyond target smoothness is needed by the general reusable construction.

P retains its original type and its given `TopologicalSpace` instance. A chosen new chart instance shadows any previous charted-space structure, without changing the topology. No old source atlas, compatible-transition field, global inverse, surjectivity, or global injectivity is an input.

The unchanged reference implementation constructs
`coveringChart hp x = (hp.localInverseAt x).symm.trans (chartAt H (f x))`.
The sources cover P. Every lifted chart transition equals the corresponding target transition on its actual domain, and that domain is contained in the target transition domain. Thus target smooth compatibility, restricted along this concrete equality, proves source smooth compatibility. For a Euclidean target the target charts are identities and these transitions equal identity on their domain. Distinct inverse branches remain allowed.

Reference implementation, exact existing APIs:
`stable435/differential-geometry/DifferentialGeometry/Topology/Manifold/CoveringAtlas.lean`:
- lines17–65: actual charts and the charted-space structure;
- lines36–57: transition-domain inclusion and equality;
- lines70–83: `covering_isManifold`;
- lines166–184: `covering_projection_isLocalDiffeomorph`.
Despite the covering names, its only map hypothesis is `IsLocalHomeomorph` (line14); neither a covering-map hypothesis nor surjectivity is present.

Mathlib `IsLocalHomeomorph.chartedSpace` in `Geometry/Manifold/ChartedSpace.lean:600` goes in a different direction: it pushes charts to the codomain and requires surjectivity. It cannot be directly applied here. The inspected reference already supplies the required source pullback construction, so no new atlas-compatibility proof was duplicated.

The root selected Lashof1970 Lemma1, printed p91, as the published source contract. This batch implements the smooth local-homeomorphism bridge, not its PL counterpart and not the production of f. The remaining S2 input is an actual local homeomorphism of the noncompact puncture into Euclidean4 from the appropriate open-immersion theorem. No such map is constructed or assumed to follow merely from a name in this batch.
