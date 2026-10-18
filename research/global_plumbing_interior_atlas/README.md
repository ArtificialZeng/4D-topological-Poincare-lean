# Actual topological four-dimensional interior atlas

`formal435/Poincare4D/GlobalPlumbingInteriorAtlas.lean` constructs

```lean
GlobalPlumbingInteriorAtlas.chartedSpaceInterior negative :
  ChartedSpace (EuclideanSpace ℝ (Fin 4))
    (GlobalPlumbingInterior.InteriorSpace negative)
```

on the existing subspace topology of the independently defined intrinsic open interior of the actual global self-plumbing quotient. Neither a covering atlas nor a manifold-recognition conclusion is assumed. No earlier source or aggregate is changed.

## Actual coverage

For a local-piece point, the physical closed crossing bounds both coordinate norms by `portRadius`. Its intrinsic interior predicate says that at least one coordinate norm is strictly less than `normalRadius`. If the point does not belong to the strict open crossing, the other coordinate norm must equal `portRadius`. The point is then exactly an actual left or signed-right outer port, with strict normal radius. In the right case the actual involutive twist recovers the port coordinates; no unsigned chart is substituted. The proved port-range theorem places this point in the corresponding actual seam map.

For an outside-piece point, membership of the actual outside base already gives distance at least `portRadius` from each hole center. The intrinsic interior predicate supplies strict outer base radius and strict normal radius. If the point fails the strict outside chart conditions, its distance from a hole center must equal `portRadius`. Subtracting that center gives an actual sphere coordinate, and the actual outside-port formula identifies the point with a point in the corresponding actual seam map.

These two exhaustive arguments prove `interiorSet_covered` by the local chart, the outside chart, and the two seam charts. They do not assume a finite-cover oracle. Conversely, all four maps are proved to take their whole domains into the intrinsic interior. For each seam this uses the low/high definitions of the actual map: the local normal coordinate remains strict, and the translated outside base stays strictly inside radius three by the norm bound on the actual source annulus.

## Assembly in the original topology

Each source is an actual open subset of `Complex × Complex`. `ambientEquiv` is a genuine continuous real linear equivalence to `EuclideanSpace ℝ (Fin 4)`, constructed from the proved finite dimension equality. Thus each source has an actual full-source coordinate partial homeomorphism to the Euclidean model.

The two non-seam maps are the actual open embeddings from `GlobalPlumbingInteriorCharts`; the seam maps are the actual open embeddings from `GlobalPlumbingSeamOpen`. Restricting their codomain to the intrinsic interior preserves open embedding, proved by composition with the actual open subtype inclusion. `lift_openEmbedding` extends each source-coordinate partial homeomorphism to an actual chart of the interior. `atlasChart_source` proves that its source is exactly the image of the corresponding actual chart map. The preceding proved coverage therefore selects a chart at every point and constructs the actual `ChartedSpace` structure.

This is a real four-dimensional **topological** atlas on the actual open interior. It does not assert smooth compatibility, a rounded compact manifold structure on the whole closed plumbing quotient, a zero-framing comparison, or a four-dimensional Casson tower. Those statements are not fields of this construction.

## Verification and scope of the evidence

Lean 4.35.0-rc3 built the frozen module successfully with 3423 jobs, no warnings and no errors. All 28 public definitions/theorems/types and the three chart-index constructors were queried for axioms: all 31 queries use only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx` or additional axiom. The final source SHA256 is `cd52a295148d298739ce4c5e0890a2ae41d2d8f0bb86b9a1b4f73c6cba4c949e`.

`build.json`, `build.log`, `AxiomAudit.lean`, `axioms.json`, and `axioms.log` record the commands, checked declarations, and unchanged before/after hashes of this source and six geometric dependencies. An independent peer read of the complete coverage and atlas assembly found no substantive semantic issue; frozen-source independent kernel verification is being recorded separately by that reviewer.
