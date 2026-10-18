# CylinderInteriorOpen — actual manifold openness and strip consumers

Frozen author source: `CylinderInteriorOpen.lean`, SHA256 `7842072145a211cd1e020ddd182d8682b2156cfd567044a6b3ea1768d9036a2b`. No earlier frozen source or canonical/reference file was edited.

## Exact result and original inputs

`isOpen_image_sourceInterior` takes a finite-dimensional real normed model E, a topological space X with its actual `ChartedSpace E X`, and the original continuous injective map

    h : [-4,5]×X → ℝ×X.

It proves the ambient openness of `h '' CylinderImageStrip.sourceInterior X`. The model is the whole vector space E, so X is locally modelled on a boundaryless Euclidean space. There is no assumption that a half-space model is boundaryless, and no replacement of a boundary chart by a squared normal diffeomorphism. There is no smoothness, compactness or Hausdorff hypothesis for X in this openness theorem, no desired open-image premise, and no global h inverse.

The actual open interval U=(-4,5) is an `Opens ℝ`. Its product with X has the existing open-subspace/product charted structure. The source map j:U×X→[-4,5]×X is the literal inclusion; its continuity and injectivity are proved. Restricting the original h through this j gives a real continuous injection of boundaryless manifolds.

The product model has the usual product/max norm. The proof does **not** declare it an inner-product norm. It uses the existing finite-dimensional continuous linear equivalence from ℝ×E to the Euclidean space of the same finrank, then existing `chartedSpaceTransHomeomorph` to transfer both actual product charted structures to that common Euclidean model. The already proved native manifold invariance-of-domain theorem now makes the entire range of h∘j open. An explicit two-direction range equality identifies that range with the original h-image of sourceInterior. It does not claim h is an open map on its entire closed source.

## Direct consumers, not separate hypotheses

`strip_subset_range` directly calls the accepted compact-strip producer, supplying its former openness premise by the new theorem. Its extra original data are X Hausdorff/compact/connected and 0<δ≤1/12 with actual complete-source height error≤δ. It produces the full central strip containment.

`parameter_strip_subset_total_image` does the same for a jointly continuous, fibre-injective family over an arbitrary topological parameter P. It proves P×strip lies in the literal total family image. P has no compactness, local compactness, separation or manifold assumptions. No geometric openness certificate is supplied by the caller.

`isOpen_image_sourceInterior_torus` is an actual period-eight-torus instance for X=(Fin m→AddCircle 8), all m including0. Existing `AddCircle.homeomorphCircle` transports native Circle Euclidean-one-dimensional charts to AddCircle 8 on its existing quotient topology. The existing finite-product chart construction gives the actual torus atlas. The general theorem then applies with the finite-dimensional model Fin m→EuclideanSpace ℝ (Fin1). This terminal has no generic E/model/atlas input: the unused enclosing generic variables were explicitly omitted. It does not silently identify an arbitrary circle quotient with an already chosen charted space.

## Exact reused interfaces

- Native `DifferentialGeometry/Topology/InvarianceOfDomainManifold.lean`, `isOpenMap_of_continuous_injective` (lines78 onward): continuous injection between charted spaces with the same finite-dimensional real inner-product model.
- Native `DifferentialGeometry/Topology/Manifold/ModelTransport.lean`, `chartedSpaceTransHomeomorph` (line14): actual chart composition with a model homeomorphism.
- Mathlib `Geometry/Manifold/HasGroupoid.lean`, `TopologicalSpace.Opens.instChartedSpace`, and `Geometry/Manifold/ChartedSpace.lean`, `prodChartedSpace` and `piChartedSpace`: original open-subspace/product/finite-product atlases.
- Mathlib native Circle chart and AddCircle-to-Circle homeomorphism for the concrete torus.
- The already nonauthor-reviewed CylinderImageStrip object from `cylinder-strip-root-independent/objects/` is reused read-only. The present proof's author also authored the strip source; this present gate is not called a nonauthor review of either.

## Compilation and remaining scope

The complete final source compiled under official Lean4.35, session26305 DONE0, with zero diagnostics. Development logs retain two elaboration fixes and the removal of unused section-variable hypotheses in the torus instance; no mathematical premise was added to replace the desired result.

The fresh all-declaration author gate is `cylinder-interior-evidence/verify.py`. It excludes development/author target fallback, loads the accepted strip peer object explicitly, freshly compiles the entire new source, enumerates all defining-module constants including private/generated, and checks their full transitive axioms against the standard three. Selected source/control/native object/sidecar hashes are checked before/after. Prior library caches are reused read-only, not rebuilt or fully reaudited as a library.

Final author gate session67189 DONE0: fresh1 complete100-line source zero diagnostics, **7 compiled declarations /4 public**, all transitive axioms in the standard three. The actual loader has **5053 modules** (the one fresh target, the one accepted strip peer object and5051 native old modules). **14996** selected source/control/object/sidecar hashes are unchanged, including all four earlier frozen sources. Every generated declaration is in the native census.

This file genuinely removes the interior-image-open input for the stated boundaryless model and for the concrete period-eight torus. It does not construct the cylinder α, its conjugated h₁ or pasted h₂, or derive those maps' collar/height estimates, global periodization, deformation or open-immersion realization. No full E–K or original Poincare theorem is claimed.
