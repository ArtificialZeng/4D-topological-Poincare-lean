# OriginalLocalExtension — independent target review

**FINAL PASS.** No semantic blocker or source correction was identified. Official Lean 4.35 independent session **77049 DONE0** rebuilt the complete frozen 21-source closure in a new empty research-objects directory and checked every compiled declaration, including private and generated declarations. This is a review of the actual local extension producer, not the full Edwards–Kirby deformation theorem or the Poincaré endpoint.

## Authorship and reading scope

The reviewer did not author root `OriginalLocalExtension.lean` and read all **274 lines**, including every private helper. To check its real interfaces rather than relying on terminal theorem names, the reviewer also read all **326 lines** of `SmallTorusLift.lean` and all **239 lines** of `ParametricRadialCompactification.lean`. These two terminal producers were written by other authors and have separate cross-review assigned by root. The accepted earlier `original-torus-independent` review is retained as prior semantic evidence for the actual torus and central-agreement chain.

Seven of the 21 prerequisites were previously authored by this reviewer: CylinderImageStrip, CylinderOrbitFibers, CylinderInteriorOpen, CylinderTorusHomeomorph, AlphaRectangles, AlphaFour and AlphaConjugatedFamily. Consequently the present mechanical rebuild is independent of all author research objects, and the new root target has a non-author semantic review, but this is **not** a claim that all 21 sources received non-author mathematical review by this reviewer. AlphaConjugatedFamily separately passed the other agent's `alpha-conjugated-independent` review at the same frozen SHA.

The exact reviewed target SHA256 is `7db81fe363e41c984bd5e8d62d7243d893d7e0d201e7991b6d30a8ea4e8d8e0f`. The final author verification was locked before starting at SHA256 `7a7b4ecc7cb0482ac8434f4a37903b21fb69c237057cfaca0da73fb91415615a`.

## Actual original parameter neighborhood

`originalTorusFinFamily` conjugates the already constructed actual original torus family by the literal first-coordinate/tail `torusSplit` homeomorphism. Its forward and inverse joint continuity and exact inclusion normalization are inherited for that same family.

`originalExtensionParameters` is a real open neighborhood, formed by intersecting two independently established compact-open conditions. The first is the small native torus displacement-chart condition produced by SmallTorusLift; the second requires the **original embedding's** actual error on the whole compact two-cube to lie in the open ball of radius 1/4. The second condition comes from joint evaluation and the compact-open maps-to-open theorem, not from a desired lift or height estimate. The original inclusion belongs to both conditions: its torus family is exactly the identity and its raw embedding error is zero. Thus the construction has a concrete nonempty parameter neighborhood.

The final `originalExtensionNeighborhood` is open in the original `Emb4` itself. It is the actual range of the open embedding obtained by forgetting the two successive open restrictions. Its inverse parameter homeomorphism is the embedding's homeomorphism onto that range. The final central equality uses `apply_symm_apply` and evaluates the resulting equality of original `Emb4` points; it therefore extends the very input embedding, rather than a second existential witness or an abstract equivalent parameter.

## Genuine lift and exact central representative

SmallTorusLift uses the native period-8 cover and its actual chart restricted to the real interval (-1,1). Compactness of the torus produces an open parameter condition; no compactness of the parameter space is required. Its forward map is the original point plus the chart-selected displacement. The inverse uses the same displacement evaluated at the actual inverse torus image. Both inverse identities follow from the exact cover identities, producing a genuine Euclidean homeomorphism, joint forward/inverse continuity, and uniform displacement less than 1.

`originalEuclideanLift_central` does not infer a literal real equality just from equality modulo the lattice. It first proves that the lift and original image have the same **native** torus cover using `originalTorusHomeomorph_central`. Independently, the raw original-map error is less than 1/4 in the sup norm, hence every coordinate representative difference is less than 1. The actual small-chart inverse uniqueness theorem then supplies the literal equality on the entire closed two-cube. No global injectivity of the quotient cover is assumed, and the height-only estimate is never substituted for full metric smallness.

## Supported radial modification and both norm conditions

The supported map is a fixed construction on that same Euclidean lift: rescale by 2/3, apply the actual radial compactification, and rescale by 3/2. The terminal radial proof supplies joint continuity even across its norm-2 seam by one uniform displacement bound; the parameter space need not be compact. Inverse continuity uses the inverse bound obtained from the forward bound and the inverse identity. The rescaling directions agree with the native convention. The resulting map and its inverse are pointwise identity outside the strict coordinate three-cube.

The radial retention theorem requires **both** the source norm and its lifted-image norm to be at most 3/2. The consumer proves both. On the closed unit cube, the source sup norm is at most 1. The previously proved literal two-cube lift formula, the independent original error below 1/4, and the triangle inequality bound the lifted image by less than 5/4. The proof therefore legitimately invokes radial retention. The global lift displacement bound of 1 alone would not give the needed image norm; the source correctly uses the separate stronger original-embedding condition.

At the original inclusion, the actual torus is identity, its actual Euclidean lift is identity, and the radial/rescaled construction remains identity. The final theorem gives one family `G` on an actual open neighborhood of the original inclusion, joint continuity of both `G` and `G.symm`, exact original-inclusion normalization, exact agreement with each original input embedding on the **whole closed unit cube**, and both directions fixed off the strict open three-cube. No lift, supported extension, desired inverse, or extension certificate is a caller hypothesis.

## Complete independent mechanical evidence

The independent search path consists of the initially empty `original-local-independent/objects` overlay followed by native package/Mathlib/reference/canonical/toolchain paths. All **21** frozen research modules, including the two cross-directory terminal modules, are rebuilt in actual import order. Every author/development/earlier peer fallback for those 21 objects is excluded. Runtime loader records confirm that each is selected from the new independent overlay.

The whole-source gate found exactly the declared **one** pre-existing deprecation warning in `ParametricRadialCompactification.lean:215:40`: `Set.mem_setOf_eq` is deprecated in favor of `Set.mem_ofPred_eq`. Its exact log is preserved. All other sources, including the reviewed target, have empty diagnostic output. No warning was silently treated as zero diagnostics.

The complete fresh environment owns **572 compiled declarations / 308 public declarations** across these 21 modules. The target owns **52 compiled / 26 public declarations**. Native transitive `collectAxioms` checked every one, including private/generated declarations; all use only `propext`, `Classical.choice`, and `Quot.sound`. The exact module/name/internal/private/axiom census equals the frozen author's census. The earlier eighteen-source census remains exactly **428**, with no additions, losses or ownership changes in those eighteen modules.

There are **5,567** actual recursive source headers, comprising 21 fresh research objects and **5,546** reused old native objects. The actual loader and recursively resolved source headers agree. All **57,617** tracked source/cache/control hashes remained fixed before/after the run. The native dependencies were reused read-only, not freshly rebuilt or wholly re-reviewed here. `cache-reuse.json` gives their actual paths, source hashes, object hashes and selected artifact families; `real-headers.json`, `prior-loader.json`, and `actual-loader.json` record the real source/loading scope.

### Generated ownership: why 572, not a standalone sum

The separate native `OwnershipProbe.lean` was executed in this exact completed independent full environment (session **70168 DONE0**). It finds `OpenPartialHomeomorph.restrOpen.congr_simp` present, owned by **`Mathlib.Topology.OpenPartialHomeomorph.Composition`**, loaded from the native Mathlib object whose SHA256 is `4075bc081b227975bc4cd5076412d3795440574820ec5ca499a8e5b7b4f3ed28`. Its transitive axioms are exactly the standard three.

Thus the standalone SmallTorusLift census of 77 cannot simply be added to 428 + 16 + 52. In the combined environment SmallTorusLift owns 76; the generated congruence declaration already belongs to an earlier native module. This is an import/elaboration ownership difference, **not** a missing mathematical declaration. The exact full native census and the independently verified unchanged prior eighteen-module census are authoritative. See `ownership-verification.json`, `ownership-probe.log` and `author-census-comparison.json`.

## Scope boundary and final artifacts

This is an actual supported local extension operator for small embeddings of the original four-cube. It is not yet a time-parametrized local deformation, a relative coordinate-flag theorem, a global smoothing theorem, or the complete E–K/Poincaré result. In particular, identity of `G` off the three-cube alone does not prove that a later composition with an arbitrary original embedding is unchanged on an outer source collar; such a consumer must separately control that original collar's image. No stronger statement is attributed to this theorem.

Final evidence: `verification.json`, `runs.json`, `compiled-declarations.json`, `public-declarations.json`, `author-census-comparison.json`, `OwnershipProbe.lean`, `ownership-verification.json`, the exact warning log, both hash snapshots, runtime loader records, `REVIEW_SOURCE_FREEZE.json`, and the final artifact manifest `FINAL_FREEZE.json`. Independent objects are in `original-local-independent/objects/`. No author source, author evidence, canonical file, or shared dependency cache was modified by this review.
