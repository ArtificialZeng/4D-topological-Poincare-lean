# Actual four-dimensional alpha

`AlphaFour.lean` constructs the actual four-dimensional alpha from the proved, fixed planar map. It does not take an alpha, embedding, chart, openness, image containment or central-coordinate certificate as an input.

The source is `AlphaInterval × (Fin 3 → PeriodCircle)`, where `AlphaInterval=(-6,6)` with its existing open-subspace topology and `PeriodCircle=AddCircle 8`. The target `AlphaFourSpace=Fin 4→ℝ` retains its existing supremum norm topology. For source `(t,θ)`, the three real insertions are

```text
a1 = alphaPlane(t, θ0)
a2 = alphaPlane(a1.first, θ1)
a3 = alphaPlane(a2.first, θ2)
alphaFour(t,θ) = (a3.first,a1.second,a2.second,a3.second).
```

Each next first input is actually packaged in `(-6,6)` using the proved strict `<4` bound, rather than assumed to belong. All three inserted maps are jointly continuous. Reverse recovery of the third, second and first planar input from the four output coordinates proves `injective_alphaFour` using the genuine planar injectivity theorem.

`alphaFour_bounds p i` proves the strict original four-cube bound for every output coordinate. `alphaFourCentralInput : C(alphaCube 3,AlphaFourSource)` is the actual quotient-coordinate map `(x0,class8 x1,class8 x2,class8 x3)`. `alphaFour_central` proves `alphaFour(centralInput x)=x` pointwise on the entire original cube. This is equality in the original target space, not an equality of unrelated source and target types.

`alphaFour_coordinate_eq_zero` proves that each zero phase gives its corresponding zero output coordinate. `alphaFour_initialCoordinateFlag` consumes these three actual equations to prove all four required initial-coordinate image inclusions. It deliberately makes no assertion that the entire inverse image of a coordinate plane is the chosen subtorus, since the opposite rectangular midpoint can also have zero second coordinate.

`isOpenEmbedding_alphaFour` follows from continuity and injection by the already proved equal-dimensional manifold invariance of domain theorem. Actual period-eight circle charts, finite product charts and the native open-interval chart supply the source atlas. The product model `ModelProd ℝ (Fin 3→EuclideanSpace ℝ(Fin 1))` and the native target `Fin 4→ℝ` are transferred by explicit continuous linear equivalences to `EuclideanSpace ℝ(Fin 4)`. No claim that a supremum product norm is an inner-product norm is used, and no boundaryless assumption is placed on a manifold with boundary.

The output is an open embedding with bounded image and central identity. It does not assert equality of its image with the open four-cube, smoothness, properness as a map to all of ℝ⁴, a supported Euclidean extension, or the full E–K/Poincaré conclusion. The upstream original-family conjugation and subsequent supported extension remain separate consumers.

## Frozen source and verification role

The new source has 177 lines, SHA256 `4304c7464f512f942bb754b3da81322468bc0b2c6b778b675849bb2765bcc9b5`. Development official435 session43453 completed exit0 with an empty log. `AlphaFour-source-freeze.json` fixes this source and the exact twelve-source AlphaPlane prerequisite closure. The author wrote AlphaFour and some of those older sources, so the thirteen-source fresh check is author integration, not thirteen independent mathematical reviews. Existing native Mathlib/reference/package/toolchain caches are reused read-only; no canonical, old frozen proof or old cache is edited.

## Final author gate

Official Lean 4.35.0 session **60833 DONE0 PASS** freshly compiled all **13** whole research sources from empty own objects, including AlphaFour and its exact twelve-source geometric prerequisite closure. All thirteen whole-source logs are empty. Native enumeration checked **296** compiled constants (private/generated included), with only `propext`, `Classical.choice` and `Quot.sound`. AlphaFour itself contributes **36** compiled constants and **13** public declarations; three are source/target abbreviations, so the public count is not presented as thirteen independent theorems.

The final actual loader selected **5,555** module headers: all thirteen fresh regular research objects and **5,542** old native dependency objects. This matched the recursively resolved source-header set exactly. All **57,585** tracked source/cache/control hashes remained unchanged. No old object for any of the thirteen research modules was available on the fallback paths. The exact original AlphaPlane source-freeze and successful author verification were included in the immutable control hashes.

`alpha-four-evidence/verification.json`, `runs.json`, `compiled-declarations.json`, `public-declarations.json`, `actual-loader.json`, `prior-loader.json`, `cache-reuse.json`, `real-headers.json` and both hash snapshots give the machine evidence. `verify.py` and `environment.json` record the exact runner and environment. `FINAL_FREEZE.json` freezes the new source, report and verification artifacts. This author integration check does not replace the distinct non-author reviews of the component proofs.
