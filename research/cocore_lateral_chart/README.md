# Actual co-core lateral chart and full attachment disk

**FINAL AUTHOR PASS**, two frozen proof sources / 36 public declarations (20 + 16), official Lean 4.35.0. All imports outside this new batch are verified canonical dependencies; there are no raw dependencies. No canonical, reference, configuration, or previous frozen proof source was edited.

Namespace: `Poincare4D.CocoreLateralChart`.

The explicit complex parameter source is

`source = {z : ℂ | height z.re ∈ Ioo (-3) 3 ∧ z.im ∈ Ioo (-π) π}`,

where `height` and its true global inverse are the already proved actual cut-disk height coordinate. `isOpen_source` proves that this is an open subset of the plane. `sourceCoordinates` is an actual homeomorphism to the product of the strict height interval and the existing angle window. The normal circle map is exactly `r • Circle.exp (π/2 + v)`, using the previously proved actual radius-window open embedding.

`CocoreLateralCoordinates.lean` proves `parameterMap` and `lateralMap` are genuine open embeddings into the bounded-height circle cylinder and the full real-height circle cylinder. `closedDisk_mem_source` proves, for every point of the original closed disk of radius `ExplicitPeriodicTube.radius negative`, that its complex coordinate belongs to this source. The proof uses the actual bound `δ < width < 1/8`, coordinate norm estimates, the height's global affine bounds and `2 ≤ π`; this includes the entire disk edge. `diskSource` is the resulting actual continuous inclusion, and `lateralMap_disk` is exactly the original `tubeCutDisk` pair of height and complex normal coordinates.

`CocoreLateralSphere.lean` works with the literal complete `CocoreBall.boundarySet`, whose boundary predicate also includes both height end faces. The subset `lateral` of boundary points with strict interior height is proved open in this full boundary. Its boundary predicate itself forces normal norm `r`; no lateral manifold or normal-norm premise is supplied. `lateralCoordinates` is the genuine homeomorphism from this actual open subset to the strict height interval times the actual radius-r circle.

Composing these proved maps gives `boundaryMap : Source → CocoreBall.boundarySet` and its actual open-embedding proof. The existing whole-source cylinder/ball boundary correspondence gives `boundarySphereHomeomorph`, and hence the genuine open embedding `sphereMap : Source → sphere (0 : CocoreBall.E3) 1`.

The endpoints are exact on the original entire closed disk:

- `boundaryMap_disk negative w`: the underlying co-core point is `tubeCutDisk negative w`.
- `sphereMap_disk negative w`: its Euclidean value is exactly `CocoreBall.homeomorph (tubeCutDisk negative w)`.

Both `boundaryMap_mem_range_tubeCutDisk_iff` and `sphereMap_mem_range_endDisk_iff` prove the **whole chart** preimage of the actual disk image is precisely `closedBall 0 δ` in the original complex coordinates. The reverse directions use the genuine chart injection; these are not merely one-way central or pointwise formulas. Thus the given attachment disk, with its original parameterization and edge, is a Euclidean closed disk in a real open boundary chart.

Machine evidence: `evidence/verification.json` records fresh whole-source compilation of both files with exit 0 and empty diagnostic logs; all 36 public queries use only `propext`, `Classical.choice`, and `Quot.sound`. All 4,993 actual import-header source hashes and all 5,029 tracked source/configuration/provenance hashes remained unchanged. Freeze agreement is exact, and forbidden proof tokens and unresolved imports are absent. Exact queries, logs, commands, environment, fresh objects, and before/after hashes are retained. To repeat: `python3 research/cocore_lateral_chart/verify.py` from the workspace root.

This batch does not yet identify the entire co-core/tube union with a three-ball, prove local flatness of the combined ambient boundary, give the feet and tube an independent standard ambient placement, or prove a Kirby zero-framing / preferred-longitude / Casson-handle comparison. Those remain separate geometric obligations.
