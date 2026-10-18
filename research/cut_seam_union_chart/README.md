# Actual whole-union seam membership

Two proof sources, in order:

- `CutSeamUnionDomain.lean`: 26 public declarations.
- `CutSeamUnionMembership.lean`: 6 public declarations.

The batch uses only verified canonical dependencies (477 baseline) plus its own first source. No canonical, reference, configuration or earlier frozen proof is modified.

Fix the sign `negative`, one endpoint label `b`, and an arbitrary point `w0` of the original closed normal disk. `Q negative b w0` is the actual existing `CutSeamSpatialChart.source negative b (Re w0) (Im w0)`, an open subset of `Spatial=(Real × Real) × Real`. Write its coordinates as `((s,u),v)` and `normalParameter=u+I*v`.

`goodDomain` is the actual ambient Spatial open set

```
Q intersect {p | 0<s<1 and abs(Im(gamma(s,u))) < 3*(1-Re(gamma(s,u)))}.
```

It contains the exact middle-face center for every original closed-disk parameter, including its edge. The full original cylinder parameters `q=(t,w)` are mapped to

```
endCoordinates(endParameter b t, Re w, Im w),
endParameter false t=t,     endParameter true t=1-t.
```

`tubeDomain` is the inverse image of `goodDomain`, so it is a genuine open subset of the entire original cylinder and contains the selected actual endpoint. `ambientNeighborhood` is the canonical localization obtained by removing the image of the whole unwanted tube-parameter complement and the other entire foot. Its openness is proved from the actual closed embeddings.

The final source `localizedSource` is an actual open subset of Q: it imposes goodDomain and the inverse image of that actual ambient neighborhood. `localMap` is the restriction of the proved three-dimensional chart and is an open embedding. `center` belongs to that source, and `localMap_center` is exactly the original same-sphere co-core endpoint `sphereCocore negative b (tubeCutDisk negative w0)`.

The terminal theorem is

```
localMap_mem_sphereBall_iff negative b w0 p :
  localMap negative b w0 p in range (CutDumbbell.sphereBall negative)
  iff (1/2 <= s or norm(u+I*v) <= ExplicitPeriodicTube.radius negative).
```

This is a theorem about the full actual union, not a fixed-normal-parameter path. All three coordinates vary over the actual open source. No union-membership criterion or desired coordinate equality is assumed.

The proof uses the actual radial-side theorem for the current complete foot. For a tube point in the localization, its whole original parameter lies in tubeDomain; the actual chart/tube comparison and chart injectivity recover both normal components. Conversely, when `s<1/2` and the norm bound holds, the proof constructs the original actual interval parameter `tau=(1/2-s)/2` and the original closed complex-disk parameter, and applies the already proved exact comparison. The other entire foot and all tube parameters outside tubeDomain have been removed by the constructed open ambient neighborhood.

No global collar, ambient marked standardness, Kirby-zero or preferred-framing claim is made. A separate planar corner-flattening consumer is needed to turn this disjunctive local criterion into a half-space chart.

Fresh author gate:

```
python3 research/cut_seam_union_chart/verify.py
```

`source-freeze.json` binds the two proof sources. `evidence/verification.json` records full official Lean 4.35.0 source rebuilding, all 32 public declarations (including abbreviations), standard axioms, forbidden-token/import checks and actual transitive source/configuration hashes before and after. Independent review is separate.
