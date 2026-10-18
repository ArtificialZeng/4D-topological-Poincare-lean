# AlphaConjugatedFamily independent review: FINAL PASS

Target: `AlphaConjugatedFamily.lean`, 269 lines, SHA256 `db06ae597998eab4ed5c347641638e6bd9aa47d8087dcad8e783467131c602ee`. The complete source, including all private neighbourhood and evaluation constructions, was read. `AlphaFour.lean` was also read completely, and the native compact-open subbasic-set/currying APIs were checked. No mathematical blocker, source correction or environment mismatch was found. No frozen source, author evidence, reference source or canonical file was edited.

The reviewer is not the author of this target or `AlphaFour`, but authored three frozen prerequisites: `AlphaRectanglePhase`, `CylinderStretch`, and `CylinderStretchControl`. This is an independent mathematical review of the new target and a fresh full research-closure build; it is not a nonauthor review of those three prerequisites or a fresh rebuild of the underlying library.

## Original space and actual geometry

`Emb4` is literally the subtype of `C(alphaCube 4,AlphaFourSpace)` with `Injective h`, with its original compact-open subtype topology. The source is the original four-cube in `Fin 4 → ℝ`, not an abstract replacement space. Although the subtype stores injectivity instead of `IsEmbedding`, this is mathematically an equivalent weaker representation here: compactness of the cube is proved in this source as a finite product of closed real intervals, and the actual real four-space target is Hausdorff. Continuous injective maps from this compact source are genuine embeddings. No different topology, atlas or target recognition is introduced by this representation.

The input alpha is the accepted explicit `alphaFour`, constructed by three actual planar insertions. Its original topology, injection, strict coordinate bounds, full central-three-cube identity and open image are proved by the prior geometry; none is a new certificate supplied to this target. The whole original cylinder `[-4,5]×T³` is included in the alpha source `(-6,6)×T³` by explicit interval inequalities. Its alpha image is then packaged as `alphaCylinderCube` in the original closed four-cube using the actual strict alpha bounds. The entire cylinder and every torus parameter are retained, including both height endpoints.

## How the neighbourhood is really produced

1. **Range condition.** `alphaRangeNeighborhood` is the actual compact-open subbasic condition that original `h` maps the compact set `range alphaCylinderCube` into the actual open set `range alphaFour`. Compactness is from the continuous image of the real compact cylinder, and openness is from the actual proved open embedding. Its pullback to `Emb4` is therefore open. The real original inclusion belongs to it because every cylinder point already has its explicit alpha source representative.
2. **True inverse domain.** `alphaImageInverse` is the inverse of the actual embedding-to-image homeomorphism, with domain exactly `range alphaFour`. Every use of it is preceded by a proved membership in that image. There is no purported global inverse on arbitrary `R⁴`. Native compact-source evaluation gives the jointly continuous original `h(alpha(q))`; composition with this true inverse gives the raw source-valued family.
3. **Inclusion normalization before shrinking.** On the actual inclusion parameter, injectivity of `alphaFour` and its inverse evaluation formula prove that the raw family is exactly `alphaCylinderSource q` for **all** original cylinder points. The height error is consequently zero on that entire compact cylinder, not just at a basepoint or one phase.
4. **Uniform height condition.** Curry the actual jointly continuous real height error to a continuous map into `C(AlphaClosedCylinder,ℝ)`. The set of maps taking compact `univ` into `Ioo (-1/100) (1/100)` is open by native compact-open topology. Its preimage is an actual open set in `alphaRangeNeighborhood`, and the normalized inclusion belongs to it by zero error. This handles all cylinder points simultaneously. It is not a family of unrelated pointwise neighbourhoods and does not require the embedding parameter space to be compact.
5. **Separate central margin.** The set of original embeddings mapping the compact range of the literal `alphaCubeTwoInFour` into `{x | ∀i,|x_i|<3}` is another actual compact-open open set. Its target is open because only four coordinate inequalities occur. The original inclusion belongs to it since the original coordinates have absolute value at most two. This is a condition on the **same original h**, independent of the conjugated height estimate; height smallness is never used to infer a bound on the other three coordinates.
6. **An actual open N, not an input certificate.** `alphaEmbeddingNeighborhood` is the intersection of that central-margin open set with the open image of the just-constructed height-small set under the open subtype inclusion from `alphaRangeNeighborhood`. Its openness and membership of the concrete inclusion are proved. Therefore the range, uniform height and central-image properties are obtained by an explicit nonempty open-neighbourhood construction in the original `Emb4`. The theorem does not take a chosen neighbourhood, range certificate, height certificate, image inverse or desired conjugated family as an input.

Defining these open conditions and proving the inclusion belongs to them is the actual standard neighbourhood construction, not a wrapper around assumed output data. The embedding-coordinate parameter is carried unchanged back into the range neighbourhood; the proof existentially recovering its membership does not select a new embedding or make a discontinuous choice.

## The exposed outputs are for the same h

`alphaConjugatedSource` is a continuous source-valued map and `alphaConjugatedFamily` is its continuous projection to `ℝ×AlphaFourTorus`, jointly in the original embedding parameter and the entire original closed cylinder. The literal equation `alphaConjugatedSource_formula`/`alphaConjugatedFamily_formula` is

`alphaFour(alphaConjugatedSource(h,q)) = h(alphaCylinderCube(q))`.

The real-cylinder formulation includes an explicit proof that its height belongs to the actual alpha interval. Thus it is genuinely the image-inverse conjugation of the original `h`. It is not an independently chosen map satisfying a surrogate relation.

The output is correctly **not** asserted to be a self-map of `[-4,5]×T³`: the conjugated image may cross either original cylinder height endpoint. It remains in the true alpha source `(-6,6)×T³`. Forgetting that open-interval subtype gives exactly the value type required by the existing periodization consumer.

For fixed `h`, `injective_alphaConjugatedFamily` uses equality of its actual two product components to recover equality in the alpha source; applying the conjugation formula, actual injectivity of the original `h`, and actual injectivity of `alphaCylinderCube` recovers equality of the original cylinder points. It does not assume output injection.

`alphaConjugatedFamily_height_lt` gives the strict error `<1/100` on the entire original cylinder; `alphaConjugatedFamily_height_bound` gives the convenient weak bound. `alphaConjugatedFamily_inclusion` is the literal cylinder inclusion for every point of the actual inclusion parameter. `alphaEmbeddingNeighborhood_central_image` separately exposes strict absolute-value bounds for all four coordinates of the same original `h(x)`, for every original `x∈cube 2`.

The central source coordinates are those of the original cube and the period-eight quotients. The margin `h(cube 2)⊂strict cube 3` is exactly the additional property needed to combine the full central identity of alpha with the conjugation equation later; no assertion about a full inverse image of a coordinate plane or a smooth atlas is smuggled in.

## Complete independent fresh build

Author FINAL PASS was confirmed before starting this independent gate. The final author verification SHA256 was `19b8ca57e964a011749a656a1f15df1d63b35776cb6f292163f817e220a69ecc`.

Independent session **94417 exited 0**. `verification.json` records `pass=true`. The exact fourteen-source frozen research closure was freshly compiled from an empty independent object directory:

`AlphaRectangles`, `AlphaRectanglePhase`, `CylinderImageStrip`, `CompactEmbeddingFamily`, `ParametricConjugation`, `CylinderStretch`, `CylinderStretchControl`, `CylinderOrbitFibers`, `CylinderPasting`, `CylinderQuotient`, `CylinderInteriorOpen`, `AlphaPlane`, `AlphaFour`, `AlphaConjugatedFamily`.

- Every whole source produced an empty diagnostic log, with no warning or error.
- Native `Lean.collectAxioms` checked **all 365 compiled constants**, including private/generated constants; **193 are public**. The target contributes **69 compiled / 27 public** constants, including its definitions and instances rather than only its terminal theorems.
- Every transitive axiom belongs to `propext`, `Classical.choice`, `Quot.sound`.
- Actual loader census: **5556 modules including Init**, with **5542 old library modules** reused read-only.
- Every one of the fourteen new module paths was a nonsymlink independent output object; all were absent from every allowed old base path. No author/development/other-review research target-object fallback was possible.
- **57590 tracked hashes** were equal before and after, including actual recursively resolved headers, old objects and loader sidecars, official toolchain and available project/package controls, the final freeze and environment controls, independent verifier and generated query source.
- Official toolchain: Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, arm64 Darwin Release.

Structured successful loader/census stdout in the all-declarations log is not a source diagnostic. Old Mathlib/package/toolchain and stable reference library caches were reused with exact actual-path/source/hash provenance; those libraries were not freshly rebuilt or newly independently reviewed here. All fourteen per-module final SHA256 values matched. The author/source evidence was not changed.

Reusable independent research prefix: `alpha-conjugated-independent/objects`, together with the read-only native/reference base paths recorded in its `environment.json`. The complete census, actual loader records, cache provenance and before/after hashes are retained beside `verification.json`.

## Accepted boundary

Accepted: an actual open neighbourhood of the original inclusion, true whole-cylinder range containment, jointly continuous alpha-inverse conjugation of the same original embedding, fibre injection, uniform height control, a separate entire central-cube margin, and a literal whole-cylinder inclusion witness. The new module itself does not yet apply the torus homeomorphism, construct a bounded Euclidean lift, compactify its support, produce an isotopy or prove the full Edwards–Kirby theorem. No further target or source edit was introduced by this review.
