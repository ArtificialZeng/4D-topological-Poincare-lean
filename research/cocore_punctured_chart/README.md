# Actual omitted-pole co-core attachment chart

**FINAL AUTHOR PASS**, one frozen proof source / 20 public declarations, official Lean 4.35.0. This batch has only canonical 453 and Mathlib dependencies, with no raw proof dependencies. No canonical, reference, configuration, or prior frozen proof source was edited.

Namespace: `Poincare4D.CocorePuncturedChart`.

This is an actual one-kink co-core endpoint-disk consumer. It does not assert an arbitrary-finite-kink marked comparison.

The fixed identification is

`coordinates : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr`.

The exact forward coordinates are `[Re z, Im z]`; its inverse is `x 0 + x 1 * I`. The same linear isometry is used throughout, so the genuine Euclidean closed-disk radius and every original disk parameter are preserved.

`poleBoundary` is the explicit actual co-core boundary point `(height = 3, normal = 0)`. `pole` is its value under the already proved `CocoreLateralChart.boundarySphereHomeomorph`. The actual lateral chart has height strictly between -3 and 3 everywhere, which proves `sphereMap_ne_pole` and excludes the pole from its entire range. No omitted-point hypothesis is introduced.

`complexChart : OpenPartialHomeomorph ℂ S2` is constructed from the already proved actual open embedding on its actual open complex source, using the genuine source inclusion and its inverse partial chart. `complexChart_source` states exactly that original source, and `complexChart_apply` retains its actual function on every source point.

`chart : OpenPartialHomeomorph E2 S2` precomposes that same chart with `coordinates.symm.toHomeomorph`. Its full source is exactly `coordinates.symm ⁻¹' CocoreLateralChart.source`.

The important natural, proved interfaces are:

- `closedBall_subset_source negative`: the entire Euclidean closed disk of the actual radius `ExplicitPeriodicTube.radius negative` is in `chart.source`. This follows from the previous complete complex-disk margin and the linear isometry's norm equality.
- `chart_disk negative w`: `chart (coordinates w)` has exactly the Euclidean S² value `CocoreBall.homeomorph (ActualParentKirbyBridge.tubeCutDisk negative w)`, for every point of the original full closed complex disk, including its edge.
- `pole_not_mem_target`: the explicit pole is outside the entire actual chart target.
- `pole_not_mem_image_closedBall negative`: in particular it avoids the entire marked closed disk image, with no extra source or avoidance premise.

These supply the actual chart, radius, source inclusion, omitted point and original full disk marking needed for a separate stereographic/planar-extension consumer. The source does not perform that generic planar extension, choose another compactification identification, or replace the original disk marking by an image equality.

Author evidence is `evidence/verification.json`: fresh whole-source compilation exit 0 / empty diagnostics; all 20 public queries, including the named nonempty-source instance, use only `propext`, `Classical.choice` and `Quot.sound`; all 4,994 actual import-header sources and all 5,030 tracked hashes remain unchanged; exact freeze match; zero forbidden tokens and unresolved imports. Exact queries, logs, environment, fresh objects, and before/after hashes are retained. Repeat with `python3 research/cocore_punctured_chart/verify.py` from the workspace root.

No combined dumbbell three-ball recognition, standard ambient position, preferred longitude, Kirby zero framing or Casson-handle standardness is claimed by this batch.
