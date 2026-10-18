# Actual S3 half-space charts at endpoint disk edges

All three proof sources are frozen after complete official Lean 4.35.0 direct compilation with empty diagnostics. The final fresh author gate is **PASS**: three fresh complete sources with exit 0, empty diagnostics, zero warnings; **23/23** public queries using only `Classical.choice`, `Quot.sound`, and `propext`; **5,232** actual import-header sources / **5,269** tracked records are hash-stable; no forbidden tokens or unresolved imports. Exact results are under `evidence/verification.json`; independent review remains a separate requirement. No canonical, reference, project configuration, or delivered ZIP was changed.

## Exact terminal

Namespace `Poincare4D.CutSeamEdgeChart`, theorem `exists_edge_halfSpace_chart`.

For arbitrary `negative b : Bool` and arbitrary

`w : sphere (0:ℂ) (ExplicitPeriodicTube.radius negative)`,

it constructs an actual `e : OpenPartialHomeomorph CocoreSphereChart.S3 ((ℝ×ℝ)×ℝ)` such that:

- the original endpoint `sphereCocore negative b (tubeCutDisk negative w₀)` belongs to `e.source`, where `w₀` is the same `w` included in the **closed** normal disk;
- this exact endpoint is mapped to `((0,0),0)`;
- **for every** `x∈e.source`,
  `x ∈ range (CutDumbbell.sphereBall negative) ↔ 0 ≤ (e x).1.2`.

The terminal has no coordinate-equality, good-domain, local-flatness, collar, or expected membership-equivalence hypothesis. The independent input is only the actual edge parameter, together with the Boolean side and plumbing sign.

## Construction and checked obligations

`OpenCoordinateComparison.lean` (4 public declarations) constructs the open partial comparison of two actual open embeddings with the same nonempty source. Its source is exactly the first map's range, and it maps each first-map value to the corresponding second-map value. The construction uses `toOpenPartialHomeomorph`, symmetry, and actual partial composition; it does not posit an inverse function or desired chart.

`CornerFlatteningCoordinates.lean` (6 public declarations) applies this to the frozen `CutSeamCornerFlat.parameterMap` and `flatMap`. The comparison source is the full range of the actual parameter map. For every point in this source, nonnegativity of the flattened second coordinate is precisely

`1/2 ≤ s ∨ ‖u + I*v‖ ≤ δ`.

This uses the proved full corner-flattening identity, including every radial and angular parameter, rather than only its center. The corner source is explicitly nonempty using its actual center and the already proved positive radius.

`CutSeamEdgeChart.lean` (13 public declarations) constructs an open comparison from the actual `CutSeamUnionChart.localMap` to the underlying complete spatial coordinates on `localizedSource`. The latter really is an open embedding: it is the composition of the two proved open subtype inclusions. This source is nonempty because the actual original endpoint has the independently proved localized center. Its pointwise map into S3 equals the same `sphereCocore(tubeCutDisk w₀)`.

The final chart is the **partial composition** of this original spatial comparison and the corner comparison. Its source is automatically restricted to the two coordinates' common valid open domain. For a point in this source, source membership first reconstructs its actual localized parameter and then establishes membership in the corner comparison's source. The canonical whole-union theorem `CutSeamUnionChart.localMap_mem_sphereBall_iff` gives the exact tube-plus-foot predicate at this parameter. The corner comparison proves that predicate equivalent to the chart height being nonnegative. Consequently the membership result covers the **whole final chart source**, including the complement side, and accounts for both entire original feet and the original whole tube through the canonical localization theorem.

Finally, `CutSeamCornerFlat.exists_parameterMap_center` chooses a genuine angular center for **any** original boundary-circle parameter. Thus the relevant corner center really maps to the actual original complex `w`, and its flattened value is zero. Intermediate center-coordinate equalities are derived in the terminal rather than supplied as assumptions.

Both endpoint copies and both plumbing signs remain arbitrary throughout. The right-hand signed swap, the varying physical normal radius, and the original Re/Im tube parameters are all already present in the actual canonical spatial/whole-union maps consumed here; they are not replaced by new pictures or chosen parametrizations.

## Dependencies and reproduction

The complete batch is checked against the stable canonical479 environment. All geometric imports are normal canonical imports; there is no research dependency overlay. Reproduce the author gate from the workspace root with:

```sh
python3 research/cut_seam_edge_chart/verify.py
```

It deletes stale own objects, rebuilds all three full sources in dependency order into `objects/`, independently enumerates all public declarations, queries every transitive axiom, and checks actual recursive import headers plus configuration hashes before and after. Commands, source logs, declaration queries, environment, fresh object hashes, and final result are in `evidence/`. `source-freeze.json` fixes all proof hashes, while `read-source-hashes.json` records the actual geometric interfaces read for this construction.

## Scope

This is a genuine local ambient half-space chart at every tube endpoint's transverse-disk edge. It does not assert a global bicollar or compatibility of different neighborhood collars, an ambient isotopy, global standardness of the embedded sphere or ball, a Kirby framing comparison, or completion of the four-dimensional recognition theorem. A separate frontier/interior identification can consume this chart's complete member predicate; it is not repeated here.
