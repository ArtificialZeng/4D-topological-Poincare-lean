# Smooth planar provider staging

## T1 source audit

Completed at 23:46:07 UTC before any Lean build. The missing import closure of
`DifferentialGeometry.Topology.PlanarJordan.SmoothSchoenflies` has **70 modules** and **28,376 source lines** in the pinned DifferentialGeometry tree at `fd2f07fba4c6c102ba626c59153ad98da8f0d442`. The 70 supplier sources match that checkout. The closure walk terminates at existing objects on the accepted I5 path. All import names resolve.

An independent `rg -n` over exactly these 70 files found **zero** whole-word matches for
`sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, and `native_decide`.
The scan also checked `sorryAx` and `partial` with zero matches.
Exit 1 from `rg` denotes zero matches. A second source pass distinguished Lean code from comments and strings and reached the same result. The source paths, exact SHA-256 values, imports, and both scan classifications are recorded in [manifest.json](dev/staging/manifest.json).

### Missing modules in topological build order

| # | Module | Lines |
| ---: | --- | ---: |
| 1 | `DifferentialGeometry.Topology.Diffeomorph.CompactIsotopyComposition` | 89 |
| 2 | `DifferentialGeometry.Analysis.Calculus.ProportionalTransport` | 239 |
| 3 | `DifferentialGeometry.Analysis.ODE.Flow.LinearODE.Sign` | 51 |
| 4 | `DifferentialGeometry.Analysis.Calculus.LevelPreservation` | 55 |
| 5 | `DifferentialGeometry.Analysis.ODE.TimeDependentFlow.LevelTransport` | 175 |
| 6 | `DifferentialGeometry.Topology.Diffeomorph.LevelTransport` | 191 |
| 7 | `DifferentialGeometry.Topology.Diffeomorph.DisjointSupport` | 212 |
| 8 | `DifferentialGeometry.Analysis.Calculus.SmoothTransition` | 292 |
| 9 | `DifferentialGeometry.Analysis.Calculus.SmoothMax` | 223 |
| 10 | `DifferentialGeometry.Topology.FiberwiseHomeomorph` | 144 |
| 11 | `DifferentialGeometry.Topology.Diffeomorph.Fiberwise` | 255 |
| 12 | `DifferentialGeometry.Topology.Diffeomorph.Perturbation` | 252 |
| 13 | `DifferentialGeometry.Topology.Diffeomorph.LocalizedGraph` | 612 |
| 14 | `DifferentialGeometry.Topology.Planar.CornerRounding` | 1675 |
| 15 | `DifferentialGeometry.Analysis.Calculus.SmoothCorner` | 118 |
| 16 | `DifferentialGeometry.Topology.FiniteSubdivision` | 163 |
| 17 | `DifferentialGeometry.Analysis.Calculus.CurveSubdivision` | 254 |
| 18 | `DifferentialGeometry.Analysis.Calculus.PolygonalRounding` | 334 |
| 19 | `DifferentialGeometry.External.ClassificationOfSurfaces.TriangleMeshCrosscut` | 203 |
| 20 | `DifferentialGeometry.Topology.Planar.PolygonVertexCharts` | 392 |
| 21 | `DifferentialGeometry.Topology.Planar.VertexRoundingProfile` | 208 |
| 22 | `DifferentialGeometry.Topology.Planar.CornerNormalization` | 194 |
| 23 | `DifferentialGeometry.Analysis.Convex.SegmentGerm` | 60 |
| 24 | `DifferentialGeometry.Topology.Planar.PolygonCorners` | 210 |
| 25 | `DifferentialGeometry.Topology.Planar.CornerReanchoring` | 505 |
| 26 | `DifferentialGeometry.Topology.Compactness.FiniteReplacement` | 123 |
| 27 | `DifferentialGeometry.Topology.Planar.VertexReplacement` | 146 |
| 28 | `DifferentialGeometry.Analysis.Calculus.RegularRegion` | 40 |
| 29 | `DifferentialGeometry.Analysis.Convex.AffineBasis` | 66 |
| 30 | `DifferentialGeometry.Analysis.Convex.TriangleComplement` | 110 |
| 31 | `DifferentialGeometry.Analysis.Convex.SegmentSigns` | 22 |
| 32 | `DifferentialGeometry.Topology.Diffeomorph.Graph` | 135 |
| 33 | `DifferentialGeometry.External.ClassificationOfSurfaces.PrePolygonDeletion` | 687 |
| 34 | `DifferentialGeometry.Topology.Planar.PolygonGraphCharts` | 4766 |
| 35 | `DifferentialGeometry.Topology.Planar.PolygonIsotopy` | 211 |
| 36 | `DifferentialGeometry.Topology.Planar.PolygonRounding` | 5195 |
| 37 | `DifferentialGeometry.Topology.Diffeomorph.Radial` | 736 |
| 38 | `DifferentialGeometry.Topology.Diffeomorph.Convex` | 399 |
| 39 | `DifferentialGeometry.Topology.Planar.TriangleRounding` | 765 |
| 40 | `DifferentialGeometry.External.ClassificationOfSurfaces.PrePolygonTriangulation` | 511 |
| 41 | `DifferentialGeometry.External.ClassificationOfSurfaces.TriangleMeshGeometricFree` | 877 |
| 42 | `DifferentialGeometry.Topology.Planar.PolygonDisk` | 238 |
| 43 | `DifferentialGeometry.Topology.Embedding.PeriodicCurve` | 125 |
| 44 | `DifferentialGeometry.Topology.Planar.InscribedPolygon` | 218 |
| 45 | `DifferentialGeometry.Topology.Planar.CurveRounding` | 131 |
| 46 | `DifferentialGeometry.Topology.Manifold.AddCircle.SmoothEmbedding` | 59 |
| 47 | `DifferentialGeometry.Topology.Embedding.Diffeomorph` | 178 |
| 48 | `DifferentialGeometry.Topology.Embedding.FiniteDimension` | 50 |
| 49 | `DifferentialGeometry.Topology.Embedding.ParametricGraph` | 34 |
| 50 | `DifferentialGeometry.Analysis.Calculus.SmoothExtension.HalfSpace` | 56 |
| 51 | `DifferentialGeometry.Analysis.Calculus.SmoothExtension.Closed` | 55 |
| 52 | `DifferentialGeometry.Topology.Embedding.Extension` | 537 |
| 53 | `DifferentialGeometry.Topology.Embedding.LocalDiffeomorph` | 177 |
| 54 | `DifferentialGeometry.Analysis.Calculus.Inverse.MovingImplicit` | 2010 |
| 55 | `DifferentialGeometry.Topology.Embedding.SmoothParametricGraph` | 251 |
| 56 | `DifferentialGeometry.Topology.Embedding.ParametricVelocity` | 119 |
| 57 | `DifferentialGeometry.Analysis.Calculus.SmoothExtension.ConvexOpen` | 58 |
| 58 | `DifferentialGeometry.Analysis.Calculus.SmoothExtension.JetGluing.Parametric` | 299 |
| 59 | `DifferentialGeometry.Analysis.Calculus.SmoothExtension.Quadrant` | 134 |
| 60 | `DifferentialGeometry.Topology.Manifold.IntervalExtension` | 413 |
| 61 | `DifferentialGeometry.Analysis.Calculus.LipschitzFamily` | 92 |
| 62 | `DifferentialGeometry.Topology.Embedding.Stability` | 153 |
| 63 | `DifferentialGeometry.Topology.Embedding.IntervalExtension` | 109 |
| 64 | `DifferentialGeometry.Topology.Embedding.AmbientIsotopy` | 286 |
| 65 | `DifferentialGeometry.Topology.Embedding.PeriodicCurveIsotopy` | 119 |
| 66 | `DifferentialGeometry.Topology.Planar.RoundingIsotopy` | 128 |
| 67 | `DifferentialGeometry.Topology.Planar.PolygonVertexArcs` | 122 |
| 68 | `DifferentialGeometry.Topology.Planar.VertexRoundingFrontier` | 204 |
| 69 | `DifferentialGeometry.Topology.Planar.CanonicalRounding` | 89 |
| 70 | `DifferentialGeometry.Topology.PlanarJordan.SmoothSchoenflies` | 37 |

## T2 build receipts

The overlay is [dev/staging/union](dev/staging/union). It links the accepted DifferentialGeometry objects with their companion files and puts all staged objects next to them. The staged builds used the unchanged scope Lean binary, a limit of 600 seconds and 8 GiB per process, and a queue of at most two builds. The build never writes through the accepted-object links.

Verified 70/70 modules with 70 attempts. Summed build time was 448.4 s. Elapsed time between the first start and the last completion was 238.2 s. Peak import or elaboration RSS was 2943 MiB.

| Module | Attempt | Status | Seconds | Peak RSS (MiB) | Receipt |
| --- | ---: | --- | ---: | ---: | --- |
| `DifferentialGeometry.Topology.Diffeomorph.CompactIsotopyComposition` | 1 | exit 0 | 14.87 | 2300 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Diffeomorph.CompactIsotopyComposition/001/receipt.json) |
| `DifferentialGeometry.Analysis.Calculus.ProportionalTransport` | 1 | exit 0 | 15.48 | 2473 | [receipt](dev/staging/runs/DifferentialGeometry.Analysis.Calculus.ProportionalTransport/001/receipt.json) |
| `DifferentialGeometry.Analysis.ODE.Flow.LinearODE.Sign` | 1 | exit 0 | 4.49 | 2603 | [receipt](dev/staging/runs/DifferentialGeometry.Analysis.ODE.Flow.LinearODE.Sign/001/receipt.json) |
| `DifferentialGeometry.Analysis.Calculus.LevelPreservation` | 1 | exit 0 | 3.62 | 2229 | [receipt](dev/staging/runs/DifferentialGeometry.Analysis.Calculus.LevelPreservation/001/receipt.json) |
| `DifferentialGeometry.Analysis.ODE.TimeDependentFlow.LevelTransport` | 1 | exit 0 | 4.48 | 2620 | [receipt](dev/staging/runs/DifferentialGeometry.Analysis.ODE.TimeDependentFlow.LevelTransport/001/receipt.json) |
| `DifferentialGeometry.Topology.Diffeomorph.LevelTransport` | 1 | exit 0 | 3.09 | 2725 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Diffeomorph.LevelTransport/001/receipt.json) |
| `DifferentialGeometry.Topology.Diffeomorph.DisjointSupport` | 1 | exit 0 | 3.96 | 2371 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Diffeomorph.DisjointSupport/001/receipt.json) |
| `DifferentialGeometry.Analysis.Calculus.SmoothTransition` | 1 | exit 0 | 2.98 | 2657 | [receipt](dev/staging/runs/DifferentialGeometry.Analysis.Calculus.SmoothTransition/001/receipt.json) |
| `DifferentialGeometry.Analysis.Calculus.SmoothMax` | 1 | exit 0 | 4.00 | 2665 | [receipt](dev/staging/runs/DifferentialGeometry.Analysis.Calculus.SmoothMax/001/receipt.json) |
| `DifferentialGeometry.Topology.FiberwiseHomeomorph` | 1 | exit 0 | 1.82 | 1522 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.FiberwiseHomeomorph/001/receipt.json) |
| `DifferentialGeometry.Topology.Diffeomorph.Fiberwise` | 1 | exit 0 | 6.15 | 2500 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Diffeomorph.Fiberwise/001/receipt.json) |
| `DifferentialGeometry.Topology.Diffeomorph.Perturbation` | 1 | exit 0 | 4.51 | 2529 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Diffeomorph.Perturbation/001/receipt.json) |
| `DifferentialGeometry.Topology.Diffeomorph.LocalizedGraph` | 1 | exit 0 | 3.41 | 2754 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Diffeomorph.LocalizedGraph/001/receipt.json) |
| `DifferentialGeometry.Topology.Planar.CornerRounding` | 1 | exit 0 | 4.47 | 2880 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Planar.CornerRounding/001/receipt.json) |
| `DifferentialGeometry.Analysis.Calculus.SmoothCorner` | 1 | exit 0 | 3.19 | 2629 | [receipt](dev/staging/runs/DifferentialGeometry.Analysis.Calculus.SmoothCorner/001/receipt.json) |
| `DifferentialGeometry.Topology.FiniteSubdivision` | 1 | exit 0 | 1.63 | 1379 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.FiniteSubdivision/001/receipt.json) |
| `DifferentialGeometry.Analysis.Calculus.CurveSubdivision` | 1 | exit 0 | 2.92 | 2473 | [receipt](dev/staging/runs/DifferentialGeometry.Analysis.Calculus.CurveSubdivision/001/receipt.json) |
| `DifferentialGeometry.Analysis.Calculus.PolygonalRounding` | 1 | exit 0 | 4.07 | 2664 | [receipt](dev/staging/runs/DifferentialGeometry.Analysis.Calculus.PolygonalRounding/001/receipt.json) |
| `DifferentialGeometry.External.ClassificationOfSurfaces.TriangleMeshCrosscut` | 1 | exit 0 | 3.03 | 2436 | [receipt](dev/staging/runs/DifferentialGeometry.External.ClassificationOfSurfaces.TriangleMeshCrosscut/001/receipt.json) |
| `DifferentialGeometry.Topology.Planar.PolygonVertexCharts` | 1 | exit 0 | 3.19 | 2533 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Planar.PolygonVertexCharts/001/receipt.json) |
| `DifferentialGeometry.Topology.Planar.VertexRoundingProfile` | 1 | exit 0 | 4.06 | 2652 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Planar.VertexRoundingProfile/001/receipt.json) |
| `DifferentialGeometry.Topology.Planar.CornerNormalization` | 1 | exit 0 | 5.20 | 2691 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Planar.CornerNormalization/001/receipt.json) |
| `DifferentialGeometry.Analysis.Convex.SegmentGerm` | 1 | exit 0 | 2.39 | 1753 | [receipt](dev/staging/runs/DifferentialGeometry.Analysis.Convex.SegmentGerm/001/receipt.json) |
| `DifferentialGeometry.Topology.Planar.PolygonCorners` | 1 | exit 0 | 3.89 | 2459 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Planar.PolygonCorners/001/receipt.json) |
| `DifferentialGeometry.Topology.Planar.CornerReanchoring` | 1 | exit 0 | 4.79 | 2735 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Planar.CornerReanchoring/001/receipt.json) |
| `DifferentialGeometry.Topology.Compactness.FiniteReplacement` | 1 | exit 0 | 1.83 | 1402 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Compactness.FiniteReplacement/001/receipt.json) |
| `DifferentialGeometry.Topology.Planar.VertexReplacement` | 1 | exit 0 | 5.98 | 2624 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Planar.VertexReplacement/001/receipt.json) |
| `DifferentialGeometry.Analysis.Calculus.RegularRegion` | 1 | exit 0 | 4.06 | 2115 | [receipt](dev/staging/runs/DifferentialGeometry.Analysis.Calculus.RegularRegion/001/receipt.json) |
| `DifferentialGeometry.Analysis.Convex.AffineBasis` | 1 | exit 0 | 3.14 | 1691 | [receipt](dev/staging/runs/DifferentialGeometry.Analysis.Convex.AffineBasis/001/receipt.json) |
| `DifferentialGeometry.Analysis.Convex.TriangleComplement` | 1 | exit 0 | 5.11 | 2337 | [receipt](dev/staging/runs/DifferentialGeometry.Analysis.Convex.TriangleComplement/001/receipt.json) |
| `DifferentialGeometry.Analysis.Convex.SegmentSigns` | 1 | exit 0 | 2.40 | 1631 | [receipt](dev/staging/runs/DifferentialGeometry.Analysis.Convex.SegmentSigns/001/receipt.json) |
| `DifferentialGeometry.Topology.Diffeomorph.Graph` | 1 | exit 0 | 6.18 | 2448 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Diffeomorph.Graph/001/receipt.json) |
| `DifferentialGeometry.External.ClassificationOfSurfaces.PrePolygonDeletion` | 1 | exit 0 | 6.02 | 2512 | [receipt](dev/staging/runs/DifferentialGeometry.External.ClassificationOfSurfaces.PrePolygonDeletion/001/receipt.json) |
| `DifferentialGeometry.Topology.Planar.PolygonGraphCharts` | 1 | exit 0 | 13.26 | 2910 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Planar.PolygonGraphCharts/001/receipt.json) |
| `DifferentialGeometry.Topology.Planar.PolygonIsotopy` | 1 | exit 0 | 7.92 | 2792 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Planar.PolygonIsotopy/001/receipt.json) |
| `DifferentialGeometry.Topology.Planar.PolygonRounding` | 1 | exit 0 | 91.61 | 2808 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Planar.PolygonRounding/001/receipt.json) |
| `DifferentialGeometry.Topology.Diffeomorph.Radial` | 1 | exit 0 | 7.12 | 2618 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Diffeomorph.Radial/001/receipt.json) |
| `DifferentialGeometry.Topology.Diffeomorph.Convex` | 1 | exit 0 | 7.21 | 2301 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Diffeomorph.Convex/001/receipt.json) |
| `DifferentialGeometry.Topology.Planar.TriangleRounding` | 1 | exit 0 | 7.30 | 2943 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Planar.TriangleRounding/001/receipt.json) |
| `DifferentialGeometry.External.ClassificationOfSurfaces.PrePolygonTriangulation` | 1 | exit 0 | 4.68 | 2546 | [receipt](dev/staging/runs/DifferentialGeometry.External.ClassificationOfSurfaces.PrePolygonTriangulation/001/receipt.json) |
| `DifferentialGeometry.External.ClassificationOfSurfaces.TriangleMeshGeometricFree` | 1 | exit 0 | 8.58 | 2530 | [receipt](dev/staging/runs/DifferentialGeometry.External.ClassificationOfSurfaces.TriangleMeshGeometricFree/001/receipt.json) |
| `DifferentialGeometry.Topology.Planar.PolygonDisk` | 1 | exit 0 | 6.67 | 2629 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Planar.PolygonDisk/001/receipt.json) |
| `DifferentialGeometry.Topology.Embedding.PeriodicCurve` | 1 | exit 0 | 12.79 | 2262 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Embedding.PeriodicCurve/001/receipt.json) |
| `DifferentialGeometry.Topology.Planar.InscribedPolygon` | 1 | exit 0 | 9.64 | 2397 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Planar.InscribedPolygon/001/receipt.json) |
| `DifferentialGeometry.Topology.Planar.CurveRounding` | 1 | exit 0 | 6.78 | 2516 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Planar.CurveRounding/001/receipt.json) |
| `DifferentialGeometry.Topology.Manifold.AddCircle.SmoothEmbedding` | 1 | exit 0 | 5.37 | 2552 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Manifold.AddCircle.SmoothEmbedding/001/receipt.json) |
| `DifferentialGeometry.Topology.Embedding.Diffeomorph` | 1 | exit 0 | 6.86 | 2453 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Embedding.Diffeomorph/001/receipt.json) |
| `DifferentialGeometry.Topology.Embedding.FiniteDimension` | 1 | exit 0 | 3.54 | 2439 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Embedding.FiniteDimension/001/receipt.json) |
| `DifferentialGeometry.Topology.Embedding.ParametricGraph` | 1 | exit 0 | 1.69 | 1469 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Embedding.ParametricGraph/001/receipt.json) |
| `DifferentialGeometry.Analysis.Calculus.SmoothExtension.HalfSpace` | 1 | exit 0 | 3.17 | 2634 | [receipt](dev/staging/runs/DifferentialGeometry.Analysis.Calculus.SmoothExtension.HalfSpace/001/receipt.json) |
| `DifferentialGeometry.Analysis.Calculus.SmoothExtension.Closed` | 1 | exit 0 | 3.51 | 2616 | [receipt](dev/staging/runs/DifferentialGeometry.Analysis.Calculus.SmoothExtension.Closed/001/receipt.json) |
| `DifferentialGeometry.Topology.Embedding.Extension` | 1 | exit 0 | 4.27 | 2667 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Embedding.Extension/001/receipt.json) |
| `DifferentialGeometry.Topology.Embedding.LocalDiffeomorph` | 1 | exit 0 | 2.62 | 2486 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Embedding.LocalDiffeomorph/001/receipt.json) |
| `DifferentialGeometry.Analysis.Calculus.Inverse.MovingImplicit` | 1 | exit 0 | 7.76 | 2434 | [receipt](dev/staging/runs/DifferentialGeometry.Analysis.Calculus.Inverse.MovingImplicit/001/receipt.json) |
| `DifferentialGeometry.Topology.Embedding.SmoothParametricGraph` | 1 | exit 0 | 4.72 | 2733 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Embedding.SmoothParametricGraph/001/receipt.json) |
| `DifferentialGeometry.Topology.Embedding.ParametricVelocity` | 1 | exit 0 | 6.85 | 2492 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Embedding.ParametricVelocity/001/receipt.json) |
| `DifferentialGeometry.Analysis.Calculus.SmoothExtension.ConvexOpen` | 1 | exit 0 | 3.46 | 2688 | [receipt](dev/staging/runs/DifferentialGeometry.Analysis.Calculus.SmoothExtension.ConvexOpen/001/receipt.json) |
| `DifferentialGeometry.Analysis.Calculus.SmoothExtension.JetGluing.Parametric` | 1 | exit 0 | 4.61 | 2272 | [receipt](dev/staging/runs/DifferentialGeometry.Analysis.Calculus.SmoothExtension.JetGluing.Parametric/001/receipt.json) |
| `DifferentialGeometry.Analysis.Calculus.SmoothExtension.Quadrant` | 1 | exit 0 | 3.80 | 2680 | [receipt](dev/staging/runs/DifferentialGeometry.Analysis.Calculus.SmoothExtension.Quadrant/001/receipt.json) |
| `DifferentialGeometry.Topology.Manifold.IntervalExtension` | 1 | exit 0 | 4.27 | 2727 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Manifold.IntervalExtension/001/receipt.json) |
| `DifferentialGeometry.Analysis.Calculus.LipschitzFamily` | 1 | exit 0 | 5.44 | 2224 | [receipt](dev/staging/runs/DifferentialGeometry.Analysis.Calculus.LipschitzFamily/001/receipt.json) |
| `DifferentialGeometry.Topology.Embedding.Stability` | 1 | exit 0 | 4.29 | 2627 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Embedding.Stability/001/receipt.json) |
| `DifferentialGeometry.Topology.Embedding.IntervalExtension` | 1 | exit 0 | 6.00 | 2699 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Embedding.IntervalExtension/001/receipt.json) |
| `DifferentialGeometry.Topology.Embedding.AmbientIsotopy` | 1 | exit 0 | 3.96 | 2763 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Embedding.AmbientIsotopy/001/receipt.json) |
| `DifferentialGeometry.Topology.Embedding.PeriodicCurveIsotopy` | 1 | exit 0 | 5.53 | 2751 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Embedding.PeriodicCurveIsotopy/001/receipt.json) |
| `DifferentialGeometry.Topology.Planar.RoundingIsotopy` | 1 | exit 0 | 3.99 | 2727 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Planar.RoundingIsotopy/001/receipt.json) |
| `DifferentialGeometry.Topology.Planar.PolygonVertexArcs` | 1 | exit 0 | 3.20 | 2521 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Planar.PolygonVertexArcs/001/receipt.json) |
| `DifferentialGeometry.Topology.Planar.VertexRoundingFrontier` | 1 | exit 0 | 5.24 | 2684 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Planar.VertexRoundingFrontier/001/receipt.json) |
| `DifferentialGeometry.Topology.Planar.CanonicalRounding` | 1 | exit 0 | 4.96 | 2809 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.Planar.CanonicalRounding/001/receipt.json) |
| `DifferentialGeometry.Topology.PlanarJordan.SmoothSchoenflies` | 1 | exit 0 | 5.33 | 2830 | [receipt](dev/staging/runs/DifferentialGeometry.Topology.PlanarJordan.SmoothSchoenflies/001/receipt.json) |

### Local source changes

All staged copies match the audited library sources byte for byte.


## T3 use and closure audit

The active environment was generated with the lead scope tool using this union ahead of the accepted DifferentialGeometry objects. The preceding configuration is saved as [pre-continuation4.json](environment/pre-continuation4.json).

[I5XPlanarClosure-001](build/I5XPlanarClosure-001.json) compiled `regularSublevelDiskCarrierLeaf_holds` and `i5GeometryW_of_disk_approximation`. [I5XCarrierRound-001](build/I5XCarrierRound-001.json) checks the carrier on `f x = ‖x‖² − 1`. All three official continuation modules exited 0. The [throwing audit](build/I5XAudit4-001.log) verifies the export through 63 staged modules including `smooth_schoenflies`, then audits 1,304 declaration roots across all 70 staged modules. The full closure has 81,889 constants and the axioms `propext`, `Classical.choice`, and `Quot.sound`.
