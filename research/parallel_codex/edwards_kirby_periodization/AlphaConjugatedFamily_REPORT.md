# Actual alpha-conjugated original embedding family

`AlphaConjugatedFamily.lean` starts from the actual original parameter space
`Emb4 = {h : C(alphaCube 4,AlphaFourSpace) // Injective h}` with its inherited compact-open topology. It produces a fixed open neighborhood `alphaEmbeddingNeighborhood` of the actual original inclusion, together with the same actual conjugated family. No range-containment, height-closeness, central-image, inverse or homeomorphism certificate is an input.

## Actual geometry and neighborhood construction

`alphaCylinderSource` continuously includes the **entire** original closed `[-4,5]×T³` cylinder into `(-6,6)×T³`, including both complete ends. `alphaCylinderCube` is its actual alpha-four image packaged into the original closed four-cube by the proved strict alpha bounds. It is injective. `alphaImageInverse` is the inverse of the actual embedding homeomorphism onto `range alphaFour`; it is not an inverse defined on all of ℝ⁴.

The first neighborhood `alphaRangeNeighborhood` is the compact-open maps-to set for the compact range of `alphaCylinderCube` and the actual open range of alpha-four. This set is proved open in Emb4 and contains the original inclusion, with the actual alpha source point furnishing the range witness. Joint evaluation of an original embedding on the compact alpha cylinder, followed by the image inverse, gives the actual jointly continuous source-valued conjugate on this first neighborhood.

The real height error of this actual conjugate is then curried into a continuous map to `C(AlphaClosedCylinder,ℝ)`. The preimage of the compact-open condition sending the entire compact cylinder into `(-1/100,1/100)` is an open neighborhood of the inclusion, since its actual error there is zero. The open subtype inclusion sends this back to an open original-embedding neighborhood. Thus all-parameter/all-cylinder height control is **derived**, not supplied as a field or assumed loopwise.

Independently, the neighborhood is intersected with the actual compact-open condition that the entire original two-cube map into the strict three-cube. The continuous, point-preserving `alphaCubeTwoInFour` identifies that compact source inside the original four-cube. `alphaEmbeddingNeighborhood_central_image h x i` proves the strict bound for every original two-cube point and every coordinate. The inclusion is an actual witness because `2<3`. This central margin is not inferred from the height-only bound.

## Same-family outputs

`alphaConjugatedSource : C(N×AlphaClosedCylinder,AlphaFourSource)` uses only proved membership in the actual alpha image. `alphaConjugatedFamily : C(N×AlphaClosedCylinder,ℝ×AlphaFourTorus)` forgets the interval proof from this same source-valued map. The target type is definitionally the real-cylinder type expected by the torus consumer (`AlphaFourTorus = Fin 3→PeriodCircle`). The following are proved for this very family:

- `alphaConjugatedSource_formula` and `alphaConjugatedFamily_formula`: `alphaFour(h1(h,q))=h(alphaCylinderCube q)`, with the first coordinate correctly repackaged into the actual alpha interval.
- `alphaConjugatedFamily_mem_interval`: every image-inverse interval membership.
- `injective_alphaConjugatedFamily`: injectivity of every fibre, by the original embedding injection and the actual alpha-cylinder injection.
- `alphaConjugatedFamily_height_lt` and `_height_bound`: uniform error `<1/100` and `≤1/100` on the entire original compact cylinder.
- `alphaConjugatedFamily_inclusion`: at `alphaInclusionParameter`, the same map is literally `((q.height:ℝ),q.torus)` on all of the closed cylinder.

The parameter neighborhood need not be compact. Its nonemptiness and openness in the original Emb4 space are actually proved. Compactness of all closed original cubes is proved from the native coordinate-product compactness theorem; native compact cylinder and compact-open evaluation/currying supply the uniform parameter construction. None of this uses arbitrary separate fibrewise choices of homeomorphisms.

## Remaining scope and verification role

This completes the actual alpha-inverse cylinder producer from sufficiently small original cube embeddings. It does not assert a uniform bound in the whole torus product metric, the central paste-agreement consumer, a periodic whole-space lift, radial supported extension or the full E–K/Poincaré conclusion. Those subsequent geometric consumers remain separate.

The new source body is 269 lines, SHA256 `db06ae597998eab4ed5c347641638e6bd9aa47d8087dcad8e783467131c602ee`. Official435 development session25983 completed exit0 with an empty log. `AlphaConjugatedFamily-source-freeze.json` fixes this source and its exact thirteen-source prior closure. The author wrote this source and some prerequisites, so the fourteen-source fresh run is author integration, not fourteen independent mathematical reviews. Existing native Mathlib/reference/package/toolchain caches are reused read-only. The accepted AlphaFour non-author verification is recorded among the frozen controls. No canonical or old frozen source/cache is edited.

## Final author integration evidence

Official Lean 4.35.0 session **43043 DONE0 PASS** freshly compiled all **14** whole sources from empty own objects. Every whole-source log is empty. Native enumeration checked all **365** compiled constants, including private and generated constants, and found only `propext`, `Classical.choice` and `Quot.sound`. The new source contributes **69** compiled constants and **27** public declarations; the public count includes abbreviations, concrete constructions and the local numerical `Fact` instance, rather than representing twenty-seven independent theorems.

The actual final loader selected **5,556** modules: all fourteen fresh regular research object files and **5,542** old native dependency objects. The actual module set exactly matched the recursively resolved source headers. All **57,589** tracked source/cache/control hashes were unchanged. Every older object fallback for all fourteen research modules was excluded. Frozen AlphaFour author and independent verification records, and AlphaPlane author source/control records, were among the immutable controls.

The exact verification is `alpha-conjugated-evidence/verification.json`. Its `verify.py`, `environment.json`, `runs.json`, declaration inventories, actual/prior loader records, cache provenance, recursive headers and both hash snapshots preserve the complete mechanical scope. Informational output from loader/declaration queries is separate from the fourteen empty whole-source logs. `FINAL_FREEZE.json` freezes this source, report and all final gate artifacts. The author integration check is distinct from the pending non-author review of this new source.
