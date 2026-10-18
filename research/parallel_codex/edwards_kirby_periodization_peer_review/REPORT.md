# CompactEmbeddingFamily: independent review — FINAL PASS

Reviewed source: all 60 lines of `edwards_kirby_periodization/CompactEmbeddingFamily.lean`, SHA256 `26357402a845fd410f32eacd5293e68c4bb8caad3d6e2147598f3b4478a72ec2`. This reviewer did not author the source. No source, author evidence, canonical file, or dependency cache was changed.

## Exact mathematical scope

For Hausdorff parameter P and target Y, compact K, a jointly continuous `f : C(P × K, Y)` with every fibre map injective has a closedly embedded total map `(p,x) ↦ (p,f(p,x))`. P has no compactness, local compactness, metric, or finite-dimensional assumption. K has no separately assumed Hausdorff or nonempty condition. The explicit Hausdorff P assumption is retained in this API; this review does not generalize it to all topological parameters.

The total map is continuous. Composing with projection to P gives the compact-fibre projection `P × K → P`, which is proper; `isProperMap_of_comp_of_t2` therefore gives properness of the total map. Equality of first coordinates identifies the parameter, after which the actual fibre injectivity identifies K-coordinates. Continuous, injective, closed then gives the claimed embedding. The imported properness cancellation and embedding-to-image APIs were checked against their source statements.

`Image f` is literally the range of that total map, with its subtype topology. `inverse` is the K-coordinate of the inverse of the resulting homeomorphism **onto this image**, so its continuity is joint in the original parameter and actual image point. Both `inverse_apply` and `apply_inverse` are proved on their full stated domains. The range witness in the latter recovers the same parameter. There is no chosen extension outside the image, assumed continuous inverse, assumed open map, or assumed ambient homeomorphism.

No mathematical defect or required source change was found. This is the genuine compact-image inverse needed in E–K §8 conjugation. It does not prove continuity of conjugate/identity pasting, its cross-piece injectivity, period-eight translated-fibre control, cylinder construction, or the full deformation/open-immersion theorem.

## Independent mechanical evidence

`verify.py` ran in independent session **26923**, exit 0. An initially empty own `evidence/objects/` was placed before only the official native package/reference/canonical/toolchain paths. All author new-object directories were absent; no old short-name target object was available in any fallback path.

- One entire frozen source compiled with zero diagnostics.
- Native environment enumeration found exactly **7 compiled declarations: 5 public and 2 internal generated proof declarations**. All seven transitive axiom sets are subsets of `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx` or extra axiom.
- The actual loader selected the one target from this review's fresh object directory and exactly the same **2540 old modules** as an independent dependency-only probe, total **2541 loaded modules**.
- **7624** source/control/selected-object-and-sidecar hashes were unchanged before and after. The complete actual dependency census and resolved paths are recorded. Old native Mathlib/package/toolchain objects were reused read-only, not rebuilt or newly semantically audited as a whole library.

Machine result: `evidence/verification.json`; commands and exits: `evidence/runs.json`; whole-file log: `evidence/whole-source.log`; complete compiled census: `evidence/compiled-declarations.json`; actual loader: `evidence/actual-loader.json`; before/after hashes are separate JSON files. The author census was used only as a comparison after the independent native enumeration.

The separate original-text review is `open_smoothing_source/EK8_PERIODIZATION_REVIEW.md`. No new E–K existence result is claimed by that document or this review.
