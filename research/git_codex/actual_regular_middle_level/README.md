# Actual original interior middle-level geometry

Codex implementation of the first four-dimensional ambient prerequisite identified by Whitney audit W02, needed before W03 algebraic pairing can be instantiated. No audit verdict, architecture or project completion percentage is changed by these source files.

## Same literal objects

`ActualInterior U` is the actual native open interior of `W = CappedCylinder U`.
`InteriorLevel U g c` is exactly

```
{w : CappedCylinder U // g w = c ∧ nativeModel.IsInteriorPoint w}
```

with its inherited topology. Its points do not carry a hidden regularity or desired-manifold certificate. `interiorLevelHomeomorph` identifies it with the level of the restricted original g on the actual open interior, preserving every underlying W point.

The project definition of noncriticality is the negation of `mfderiv nativeModel 𝓘(ℝ,ℝ) g w = 0`. `interiorFunction_noncritical` explicitly proves that this original derivative condition survives open restriction, actual interior recharting and the real five-coordinate linear reindexing.

## Proved outputs

- `exists_actual_interior_level_chart`: a genuine `OpenPartialHomeomorph (InteriorLevel U g c) Euclidean4` containing an original point w, from smooth original g and noncriticality ONLY AT w. It does not add regularity of other level points.
- `interiorLevelEuclideanChartedSpace`: a covering Euclidean4 atlas on that same literal point set when its points are all regular.
- `interiorLevelEuclideanIsManifold`: this exact atlas is smooth of class C∞.
- `interiorLevelEuclidean_inclusion_smooth`: its literal subtype inclusion is smooth back into the original native W. The change from the reference `MorseModel 4` atlas to Euclidean4 is proved compatible by a real continuous linear equivalence, not simply declared compatible.
- `physical_height_noncritical`: the original physical height has genuinely nonzero native derivative, proved using the orientation-correct native Icc unit tangent vector and the actual open-subtype derivative.
- `actualHeightLevel_has_chart`: an actual nonempty test instance, P=Euclidean4, U=all P, original point (0,1/2), original physical height level 1/2, with proved native interior membership and actual noncriticality.

No desired chart, submersion, abstract four-manifold, flow/product certificate, whole-W boundaryless structure, fundamental-group or geometric dual input appears in the final pointwise chart theorem. The global regularity hypothesis is explicit in the global atlas theorems only.

## Existing theorem reuse

The proof uses the reference actual implicit-function/regular-level-coordinate producers and LevelAtlas, through `DifferentialGeometry.Manifold.intrinsicInterior`, `interiorChartedSpace`, `interiorIsManifold`, and `MFDeriv.Interior`. Boundarylessness is proved for the Euclidean model ON THE ACTUAL OPEN INTERIOR; it is never asserted for all native W. The regular slab product supplier is not used to infer anything about a product factor.

The generic slice constructor `productLevelChart` only restricts an actual product coordinate chart to the literal f=c level. The actual theorem itself obtains those coordinates from the original nonzero derivative and the existing implicit-function theorem. The entire compatible atlas reuses reference `RegularLevel.Collar.LevelAtlas`.

## Reproducible build

```
python3 prepare_dependencies.py
python3 compile.py NativeInteriorLevel PointwiseLevelCharts InteriorLevelAtlas EuclideanInteriorLevelAtlas ActualHeightResident Audit
```

Frozen object banks have complementary incomplete `DifferentialGeometry` namespaces. The first script creates a PRIVATE symlink overlay from the original registered banks, with the first available matching filename winning; no original bank is changed. Exactly one missing object, the unchanged reference `Homeomorph.Transport` source, is compiled into that private overlay. This is dependency preparation, not a new mathematical contribution or a whole-library rebuild. Its exact source hash and command are recorded separately.

Actual official Lean 4.35.0 commands, saved final source hashes and all-owned transitive axiom gate are in `verification.json` and build receipts. No proof uses sorry or a custom mathematical axiom.

## Remaining geometry

This is the INTERIOR portion of the level. A full level can meet bottom(P) or top(U); its actual halfspace atlas and end transversality remain separate obligations. No connectedness, simple connectivity, goodness of its fundamental group, algebraic/geometric dual spheres, generic disk family, π₁-negligible disk complement, DET, handle cancellation or proper product is inferred. Four-dimensional chartedness alone supplies none of those hypotheses.
