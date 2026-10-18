# Descent and canonical normalization: scoped nonauthor review

PASS for the two sources below, at the exact current hashes matched to their successful official Lean 4.35.0 receipts. This is a semantic/source-receipt review; no files were rebuilt and no old dependency audit was repeated. The reviewer authored the local/canonical point-inverse prerequisites, but neither target reviewed here.

- `canonical_normalization/CanonicalNormalization.lean`: 76 lines; SHA256 `010e9802ae620343a635f41bf1b4abf864a6ac9983c72c5b5018f6714b728d34`. Receipt `canonical_normalization/build/CanonicalNormalization-001.json`: exit 0. Its adjacent log contains only the recorded standard-three-axiom query output.
- `contraction_descent/AmbientContractionDescent.lean`: 119 lines; SHA256 `29cb9d5dd4a36f9ac3eb68721607a3a06a328b384d7ddc419fee703071c7d02b`. Receipt `contraction_descent/build/AmbientContractionDescent-003.json`: exit 0. Its adjacent log contains only the recorded standard-three-axiom query output.

## AmbientContractionDescent

`contract_agrees` preserves the original `UniformlyAgree` relation on a single spatial neighborhood. From the given witness `(W,T)` it chooses an actual ball `V` about zero inside `W`. Convexity is used to keep the contracting base in `V`. The continuous map `J` is the actual shifted ambient tangent pair followed by the original inclusion into `W`; `J ⁻¹' T` is open and contains the whole time-parameter section. The two `shiftedPoint_totalInclusion` identities identify its images with both original representatives. `contract_source_iff` then supplies both genuine source memberships, and the original equality supplies the complete ambient output equality. No pointwise-germ relation replaces the uniform relation, and no compactness of the parameter is asserted or needed here.

`germ_contract_eq_of_germ_eq` uses the existing quotient equality criterion. `contractGerm` chooses a genuine convex representative, while `contractGerm_eq` proves independence of that choice for the whole time germ. `contractGerm_zero` uses the actual contraction's time-zero whole-source agreement, rather than only a zero-fibre identity. The original ambient tangent pair is retained; this is not a change to the tangent microbundle of the open domain.

## CanonicalNormalization

`canonical_normalized_endpoint` does not conclude equality of the original moving-base germs from zero-fibre equality. It first produces a ball representative `R` of the original formal germ, then obtains an actual regular representative `g` and one uniform zero-fibre neighborhood from `exists_regular_point_inverse R`. It shrinks only the base domain of the actual differential representative to a convex ball `S`. The physical second tangent point remains an arbitrary ambient point, so the proof does not silently require that point, or the inverse's neighborhood `W`, to lie in this new ball.

The local source/value facts are explicitly transported through `totalInclusion` to produce `hz` with both actual zero-fibre source memberships. They are used only after both genuine ambient contractions: the directly read `normalized_endpoint_germs_eq` constructs the open whole-section source `{(a,x;y) | y-x ∈ W}` at time one, where the contraction is exactly the original zero-fibre map at `y-x`. Thus the conversion to a whole moving spatial germ uses the actual contraction formula and an open neighborhood of the entire diagonal.

The equality `hginv` is proved by `pointInverse_eq_of_point_inverse` on the representative `R` and the same actual local inverse witness. It identifies this existentially constructed `g` with the already quotient-defined `pointInverse F`. The terminal statement therefore compares the contraction of the original `F` with the contraction of the differential of that exact canonical inverse; it does not select a different endpoint inverse or assume desired endpoint agreement.

## Evidence and boundary

The two matched receipt logs query respectively one and four public terminals, all with exactly `[propext, Classical.choice, Quot.sound]`. This is reuse of their recorded successful builds, not an independent fresh compile or a fresh audit of all owned declarations. Failed earlier runs are not acceptance evidence.

These results establish quotient descent and equality of the actual normalized endpoints. They alone do not construct a single homotopy from `F` to its inverse's differential, nor a formal-side simplicial homotopy equivalence. Those are separate assembly obligations. They make no global S2, DET, Casson-handle standardness, or unconditional Poincaré claim.
