# Environment diagnosis — LEAD-CX-UNIFY-ENV

Claude leads; environment task only. All external paths are read-only. No rebuild has been started.

## Root cause

Lean 4.35.0 `Lean.Util.Path.SearchPath.findWithExt` chooses the FIRST directory containing a top-level package directory or object, then constructs the complete module path there. It does not fall through if that module is missing. Thus concatenating package overlays is not a per-file union. Directory symlinks are followed in this inventory.

## Family environments and package selection

### ideal
Environment: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_theorem81_final/environment/environment.json`
SHA256: `052a404186d7027de0f380bc785801e8b3496ed5f34a6cb8db307dc5580c9a00`
- `Mathlib` resolves under `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_type_ii_second_port_components/mathlib-overlay`; 3989 objects visible.
- `DifferentialGeometry` resolves under `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking/actual-signed-coface-build/dg-overlay`; 1373 objects visible.
### adapter
Environment: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_ideal_adapter/environment/environment.json`
SHA256: `70804f0acc1ebc3c91fdaa35858954f8bba652d08466dc1e15bf80def10ab5fa`
- `Mathlib` resolves under `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_type_ii_second_port_components/mathlib-overlay`; 3989 objects visible.
- `DifferentialGeometry` resolves under `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking/actual-signed-coface-build/dg-overlay`; 1373 objects visible.
### actual
Environment: `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_collar_endpoint/environment/environment.json`
SHA256: `7a2480d01a2efc187f19ae26a21ba92cecff95681f00e55cfe577cba6a303333`
- `Mathlib` resolves under `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/actual_native_twist_room/dependency_objects`; 4080 objects visible.
- `DifferentialGeometry` resolves under `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_signed_corner_coordinates/supplier_overlay`; 1765 objects visible.
### terminal
Environment: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_chain_terminal/environment/environment.json`
SHA256: `ab72cac51014883030c7619253b9d87a557d32737dbd4205c6aaf723137f0c76`
- `Mathlib` resolves under `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/actual_native_twist_room/dependency_objects`; 4080 objects visible.
- `DifferentialGeometry` resolves under `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_signed_corner_coordinates/supplier_overlay`; 1765 objects visible.

## Mathlib identity

Local checkout HEAD: `56a005855ea17e0b0958f73ec801ae140b0a1679`. Every one of the 3,987 common Mathlib module objects is byte-identical across the two families (not merely the sample headers). This establishes identical common base objects; it does not assign an upstream commit to additional locally built modules. There are 93 additional actual-side Mathlib modules and two additional ideal-side modules.

| Module | SHA256 on both sides |
|---|---|
| `Mathlib.Topology.Basic` | `ce530d893979e1e64ac69f64676c78c9fa860f4285b99d55b34c9234eea7c62d` |
| `Mathlib.Topology.Defs.Basic` | `79ec267388d3c1dc4c0c393464be99e334661ea698f3184ed459ca9baaf5e753` |
| `Mathlib.Geometry.Manifold.IsManifold.Basic` | `808f4e85346fa396b193778038be5f02ea30696351390d6e8a07205fb5610004` |

The samples on both sides resolve through symlinks to the same canonical Mathlib build files. Complete logical paths, physical paths and hashes are in `environment/package_comparison.json`.

## Exact differing DG objects

There are 1,319 byte-identical overlapping DG objects, 21 differing overlapping DG objects, 425 actual-only modules, and 33 ideal-only modules. All 21 differing objects below select the canonical stable435 object on the ideal side and the older `research/parallel_codex/proper_morse_handle_charts/reference-objects` object on the actual side (full paths and SHA256 in the JSON). Whether these differences affect the joint reachable closure is checked separately.

- `DifferentialGeometry.Analysis.ODE.Flow.CompactSupport`
- `DifferentialGeometry.Analysis.ODE.Flow.HigherRegularity.FiniteOrder`
- `DifferentialGeometry.Analysis.ODE.Flow.HigherRegularity.InfiniteOrder`
- `DifferentialGeometry.Analysis.ODE.Flow.HigherRegularity.Variational.CoproductDerivative`
- `DifferentialGeometry.Analysis.ODE.Flow.HigherRegularity.Variational.FiniteOrder`
- `DifferentialGeometry.Analysis.ODE.Flow.HigherRegularity.Variational.FirstOrderExistence`
- `DifferentialGeometry.Analysis.ODE.Flow.HigherRegularity.Variational.FirstOrderSmoothness`
- `DifferentialGeometry.Analysis.ODE.Flow.HigherRegularity.Variational.LinearMapSmoothness`
- `DifferentialGeometry.Analysis.ODE.Flow.HigherRegularity.Variational.OrbitComparison`
- `DifferentialGeometry.Analysis.ODE.Flow.HigherRegularity.Variational.SuccessorExistence`
- `DifferentialGeometry.Analysis.ODE.Flow.HigherRegularity.Variational.ZerothOrderExistence`
- `DifferentialGeometry.Analysis.ODE.Flow.LinearODE.Continuity`
- `DifferentialGeometry.Analysis.ODE.Flow.LinearODE.GlobalExistence`
- `DifferentialGeometry.Analysis.ODE.Flow.LinearODE.Inhomogeneous`
- `DifferentialGeometry.Analysis.ODE.Flow.LinearODE.Parametric`
- `DifferentialGeometry.Analysis.ODE.Flow.LinearODE.Solution`
- `DifferentialGeometry.Analysis.ODE.TimeDependentFlow.DiffeomorphismFamily.Hartman`
- `DifferentialGeometry.Analysis.ODE.TimeDependentFlow.DiffeomorphismFamily.ManifoldFlowFamily`
- `DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothDependence.Manifold`
- `DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothInSpace.Basic`
- `DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothInSpace.VariationalODE.BanachIC`

## Exact package modules missing from one family

“Missing” means invisible at the package prefix selected by that family, even if an object exists later in its LEAN_PATH. These are resolution differences, not claims that the sources do not exist.

### missing_ideal
- `DifferentialGeometry.Analysis.Calculus.Compactness.ArzelaAscoli`
- `DifferentialGeometry.Analysis.Calculus.Compactness.DiagonalSubsequence`
- `DifferentialGeometry.Analysis.Calculus.Compactness.PointwiseCompact`
- `DifferentialGeometry.Analysis.Calculus.Compactness.SmoothMap`
- `DifferentialGeometry.Analysis.Calculus.CurvePerturbation`
- `DifferentialGeometry.Analysis.Calculus.Inverse.LocalSubmersion`
- `DifferentialGeometry.Analysis.Calculus.Inverse.MatrixSmoothness`
- `DifferentialGeometry.Analysis.Calculus.Inverse.RingBounds`
- `DifferentialGeometry.Analysis.Calculus.IteratedDerivative.DirectionalJets`
- `DifferentialGeometry.Analysis.Calculus.IteratedDerivative.Pi`
- `DifferentialGeometry.Analysis.Calculus.MapConvergence.Basic`
- `DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition`
- `DifferentialGeometry.Analysis.Calculus.MapConvergence.Derivative`
- `DifferentialGeometry.Analysis.Calculus.MapConvergence.SmoothInverse`
- `DifferentialGeometry.Analysis.Calculus.MapConvergence.SmoothInverseOn`
- `DifferentialGeometry.Analysis.Calculus.Matrix.Determinant`
- `DifferentialGeometry.Analysis.Calculus.Rademacher`
- `DifferentialGeometry.Analysis.Calculus.Sard`
- `DifferentialGeometry.Analysis.Calculus.SmoothExtension.BorelHalfLine.Basic`
- `DifferentialGeometry.Analysis.Calculus.SmoothExtension.BorelHalfLine.Parametric`
- `DifferentialGeometry.Analysis.Calculus.SmoothExtension.Compact`
- `DifferentialGeometry.Analysis.Calculus.SmoothExtension.HalfSpaceExtension`
- `DifferentialGeometry.Analysis.Calculus.SmoothExtension.JetGluing.ProductMatching`
- `DifferentialGeometry.Analysis.Calculus.SmoothExtension.Local`
- `DifferentialGeometry.Analysis.Calculus.TimeJet.Commutation`
- `DifferentialGeometry.Analysis.Calculus.TimeJet.Evolution`
- `DifferentialGeometry.Analysis.Calculus.TimeJet.Matching`
- `DifferentialGeometry.Analysis.Convex.FiniteGeneralPosition`
- `DifferentialGeometry.Analysis.FiniteDimensional.Coercivity`
- `DifferentialGeometry.Analysis.FunctionalAnalysis.BilinearCoercivity`
- `DifferentialGeometry.Analysis.Integration.Measure.LipschitzChangeOfVariables`
- `DifferentialGeometry.Analysis.ODE.Flow.Complete`
- `DifferentialGeometry.Analysis.ODE.Flow.LocalIntegralCurve`
- `DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothDependence.CompactTrajectory`
- `DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothDependence.EuclideanCk`
- `DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothDependence.EuclideanLocalCk`
- `DifferentialGeometry.Analysis.ODE.TimeDependentFlow.SmoothDependence.GlobalClosedManifold`
- `DifferentialGeometry.Bundle.Hom`
- `DifferentialGeometry.Bundle.TangentOpenRestriction`
- `DifferentialGeometry.External.TauCeti.Analysis.Calculus.Sard.EqualDimension`
- `DifferentialGeometry.External.TauCeti.Analysis.ODE.Regularity`
- `DifferentialGeometry.External.TauCeti.Analysis.ODE.UniformTime`
- `DifferentialGeometry.External.TauCeti.Geometry.Manifold.IntegralCurve.Basic`
- `DifferentialGeometry.External.TauCeti.Geometry.Manifold.IntegralCurve.Extension`
- `DifferentialGeometry.External.TauCeti.Geometry.Manifold.IntegralCurve.Flow`
- `DifferentialGeometry.External.TauCeti.Geometry.Manifold.IntegralCurve.Maximal`
- `DifferentialGeometry.External.TauCeti.Geometry.Manifold.IntegralCurve.SmoothDependence`
- `DifferentialGeometry.External.TauCeti.Geometry.Manifold.MFDeriv.Curve`
- `DifferentialGeometry.Geometry.Compactness.CheegerGromov.BoundedGeometry.InjectivityRadiusDecay.Defs`
- `DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Basic`
- `DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Bounds`
- `DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.InjectivityRadius`
- `DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs`
- `DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Metric.Instances`
- `DifferentialGeometry.Geometry.Comparison.HopfRinow.Basic`
- `DifferentialGeometry.Geometry.Comparison.HopfRinow.ChartVelocityConvergence`
- `DifferentialGeometry.Geometry.Comparison.HopfRinow.EndpointContinuation`
- `DifferentialGeometry.Geometry.Comparison.HopfRinow.GeodesicSpeedBound`
- `DifferentialGeometry.Geometry.Comparison.HopfRinow.LocalGeodesicSeed`
- `DifferentialGeometry.Geometry.Comparison.InjectivityRadius.Basic`
- `DifferentialGeometry.Geometry.Comparison.InjectivityRadius.Intrinsic`
- `DifferentialGeometry.Geometry.Comparison.NormalCoordinates.Basic`
- `DifferentialGeometry.Geometry.Comparison.NormalCoordinates.ExponentialBallPartialDiffeomorph`
- `DifferentialGeometry.Geometry.Connection.ConnectionForm.Curvature`
- `DifferentialGeometry.Geometry.Connection.ConnectionForm.CurvatureBounds`
- `DifferentialGeometry.Geometry.Connection.ConnectionForm.CurvatureOperator`
- `DifferentialGeometry.Geometry.Connection.ConnectionForm.FiniteRegularity`
- `DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.Uniqueness`
- `DifferentialGeometry.Geometry.Connection.LeviCivita.Curvature.Identities`
- `DifferentialGeometry.Geometry.Connection.LeviCivita.Curvature.Sections`
- `DifferentialGeometry.Geometry.Connection.LeviCivita.Hessian.Basic`
- `DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.Christoffel`
- `DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative`
- `DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.MetricCoord`
- `DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.MetricFlatBasis`
- `DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.Model`
- `DifferentialGeometry.Geometry.Connection.MetricTrace.Connection`
- `DifferentialGeometry.Geometry.Connection.MetricTrace.CovariantDerivative`
- `DifferentialGeometry.Geometry.Connection.MetricTrace.CovariantFourTensor`
- `DifferentialGeometry.Geometry.Connection.MetricTrace.CovariantTwoTensor`
- `DifferentialGeometry.Geometry.Connection.MetricTrace.Higher`
- `DifferentialGeometry.Geometry.Connection.TensorNabla.Connection.OneJet`
- `DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Linearity`
- `DifferentialGeometry.Geometry.Connection.TensorNabla.Naturality.OpenRestriction`
- `DifferentialGeometry.Geometry.Connection.TensorNabla.Naturality.SlotPermutation`
- `DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra.ContractionLeibniz`
- `DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.Basic`
- `DifferentialGeometry.Geometry.Curvature.Components.Basic`
- `DifferentialGeometry.Geometry.Curvature.Components.Christoffel`
- `DifferentialGeometry.Geometry.Curvature.Components.LocalFrame`
- `DifferentialGeometry.Geometry.Curvature.Components.Lowering`
- `DifferentialGeometry.Geometry.Curvature.Components.RicciIdentity`
- `DifferentialGeometry.Geometry.Curvature.Components.RicciTrace`
- `DifferentialGeometry.Geometry.Curvature.Components.TraceOneForm`
- `DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.CoefficientField`
- `DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.CoefficientPullback`
- `DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.CoefficientSectional`
- `DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.Curvature`
- `DifferentialGeometry.Geometry.Curvature.Coordinates.MetricJet.KoszulIdentification`
- `DifferentialGeometry.Geometry.Curvature.Metric.Defs`
- `DifferentialGeometry.Geometry.Curvature.Naturality.OpenSubtype`
- `DifferentialGeometry.Geometry.Curvature.Riemann.Bianchi`
- `DifferentialGeometry.Geometry.Exponential.ChartFlow.Continuity`
- `DifferentialGeometry.Geometry.Exponential.ChartFlow.Coordinates.Chart`
- `DifferentialGeometry.Geometry.Exponential.ChartFlow.Coordinates.VectorField`
- `DifferentialGeometry.Geometry.Exponential.ChartFlow.Orbit.Basic`
- `DifferentialGeometry.Geometry.Exponential.ChartFlow.Orbit.Existence`
- `DifferentialGeometry.Geometry.Exponential.ChartFlow.Orbit.InverseManifoldChain`
- `DifferentialGeometry.Geometry.Exponential.ChartFlow.Orbit.PreconnectedPropagation`
- `DifferentialGeometry.Geometry.Exponential.ChartFlow.Orbit.TangentLift`
- `DifferentialGeometry.Geometry.Exponential.ChartFlow.Orbit.UniformExistence`
- `DifferentialGeometry.Geometry.Exponential.ChartFlow.Orbit.UniformUniqueness`
- `DifferentialGeometry.Geometry.Exponential.ChartFlow.Rescaling.Basic`
- `DifferentialGeometry.Geometry.Exponential.ChartFlow.Rescaling.Lift`
- `DifferentialGeometry.Geometry.Exponential.ChartFlow.Rescaling.SmallVelocity`
- `DifferentialGeometry.Geometry.Exponential.ConjugatePoint.Basic`
- `DifferentialGeometry.Geometry.Exponential.DiagonalExponential.InverseBranch`
- `DifferentialGeometry.Geometry.Exponential.DiagonalExponential.LocalInverse`
- `DifferentialGeometry.Geometry.Exponential.FiniteMetric`
- `DifferentialGeometry.Geometry.Exponential.FiniteMetric.DerivativeAtZero`
- `DifferentialGeometry.Geometry.Exponential.GaussLemma.Basic`
- `DifferentialGeometry.Geometry.Exponential.GaussLemma.Pullback`
- `DifferentialGeometry.Geometry.Exponential.Intrinsic.Agreement`
- `DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates`
- `DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Basic`
- `DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Continuity`
- `DifferentialGeometry.Geometry.Exponential.Intrinsic.Restriction`
- `DifferentialGeometry.Geometry.Exponential.Intrinsic.Velocity`
- `DifferentialGeometry.Geometry.Exponential.Inverse.Branch`
- `DifferentialGeometry.Geometry.Exponential.LocalAddition.Basic`
- `DifferentialGeometry.Geometry.Exponential.LocalDiffeomorphism`
- `DifferentialGeometry.Geometry.Exponential.MinimizingGeodesic`
- `DifferentialGeometry.Geometry.Exponential.NormalCoordinates.Framed`
- `DifferentialGeometry.Geometry.Exponential.Radial`
- `DifferentialGeometry.Geometry.Exponential.RadialGeodesic`
- `DifferentialGeometry.Geometry.Exponential.Smoothness.AtZero.Derivative`
- `DifferentialGeometry.Geometry.Exponential.Smoothness.AtZero.IntrinsicDerivative`
- `DifferentialGeometry.Geometry.Exponential.Smoothness.AtZero.Representation`
- `DifferentialGeometry.Geometry.Exponential.Smoothness.AtZero.Smoothness`
- `DifferentialGeometry.Geometry.Exponential.Smoothness.AtZero.VelocitySlice`
- `DifferentialGeometry.Geometry.Exponential.Smoothness.AtZero.ZeroSectionConstancy`
- `DifferentialGeometry.Geometry.Exponential.Smoothness.AtZero.ZeroSectionMatch`
- `DifferentialGeometry.Geometry.Exponential.Smoothness.AwayFromZero.ChartFlow`
- `DifferentialGeometry.Geometry.Exponential.Smoothness.Domain`
- `DifferentialGeometry.Geometry.Exponential.Variation.Jacobi`
- `DifferentialGeometry.Geometry.Exponential.Variation.Radial`
- `DifferentialGeometry.Geometry.Exponential.Variation.Smoothness`
- `DifferentialGeometry.Geometry.Geodesic.Chart.Regularity`
- `DifferentialGeometry.Geometry.Geodesic.Equation.FiniteMetric`
- `DifferentialGeometry.Geometry.Geodesic.Equation.FromIntegralCurve`
- `DifferentialGeometry.Geometry.Geodesic.Equation.Koszul`
- `DifferentialGeometry.Geometry.Geodesic.Equation.MetricSpray`
- `DifferentialGeometry.Geometry.Geodesic.Equation.MetricSprayFiniteRegularity`
- `DifferentialGeometry.Geometry.Geodesic.Equation.ProjectionDerivative`
- `DifferentialGeometry.Geometry.Geodesic.FiniteMetric.Homogeneity`
- `DifferentialGeometry.Geometry.Geodesic.FiniteMetric.Speed`
- `DifferentialGeometry.Geometry.Geodesic.Flow.ChartPhase`
- `DifferentialGeometry.Geometry.Geodesic.Flow.CrossVectorFieldReduction`
- `DifferentialGeometry.Geometry.Geodesic.Flow.FiniteMetric`
- `DifferentialGeometry.Geometry.Geodesic.Flow.VelocityLift`
- `DifferentialGeometry.Geometry.Geodesic.Maximal.Rescaling`
- `DifferentialGeometry.Geometry.Geodesic.Naturality.CoordinateChange`
- `DifferentialGeometry.Geometry.Geodesic.Naturality.MetricSpray`
- `DifferentialGeometry.Geometry.Geodesic.Naturality.OpenSubtype`
- `DifferentialGeometry.Geometry.Geodesic.Reparametrization.Affine`
- `DifferentialGeometry.Geometry.Metric.Comparison.CompactLowerBound`
- `DifferentialGeometry.Geometry.Metric.CompleteMetricExists`
- `DifferentialGeometry.Geometry.Metric.Construction.BumpExtension`
- `DifferentialGeometry.Geometry.Metric.Construction.CompactPerturbationCompleteness`
- `DifferentialGeometry.Geometry.Metric.Construction.Existence`
- `DifferentialGeometry.Geometry.Metric.Construction.SmoothMetricFromCoefficients`
- `DifferentialGeometry.Geometry.Metric.Euclidean`
- `DifferentialGeometry.Geometry.Metric.Family.Regularity.Pair`
- `DifferentialGeometry.Geometry.Metric.FiniteLedger.Coefficient`
- `DifferentialGeometry.Geometry.Metric.Pullback.FiniteCoefficients`
- `DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.CoerciveBilinearInverse`
- `DifferentialGeometry.Tensor.BilinearForm.Coordinates`
- `DifferentialGeometry.Tensor.LinearAlgebra.Orientation`
- `DifferentialGeometry.Topology.ClosedBall.NullhomotopyExtension`
- `DifferentialGeometry.Topology.Compactness.FiniteRefinement`
- `DifferentialGeometry.Topology.Diffeomorph.CompactLocalIsotopy`
- `DifferentialGeometry.Topology.Diffeomorph.LocalFlowExtension`
- `DifferentialGeometry.Topology.Diffeomorph.TimeDependentFlow`
- `DifferentialGeometry.Topology.Engulfing.EngulfingSequence`
- `DifferentialGeometry.Topology.Engulfing.Local.Buffers.NewmanStableBuffers`
- `DifferentialGeometry.Topology.Engulfing.Local.Buffers.RawFaceNeighborhood`
- `DifferentialGeometry.Topology.Engulfing.Local.Buffers.RestorationBuffers`
- `DifferentialGeometry.Topology.Engulfing.Local.Buffers.StaticProtectedSubcomplex`
- `DifferentialGeometry.Topology.Engulfing.Local.Charts.ChartCorrection`
- `DifferentialGeometry.Topology.Engulfing.Local.Charts.ChartPreimageStability`
- `DifferentialGeometry.Topology.Engulfing.Local.Charts.ChartSourceNeighborhood`
- `DifferentialGeometry.Topology.Engulfing.Local.Charts.CorrectedBufferedChart`
- `DifferentialGeometry.Topology.Engulfing.Local.Charts.FixedChartFromLocalModel`
- `DifferentialGeometry.Topology.Engulfing.Local.Charts.LocalOptimalApproximation`
- `DifferentialGeometry.Topology.Engulfing.Local.Charts.LocalReplacement`
- `DifferentialGeometry.Topology.Engulfing.Local.Obstacle.LocalObstacleApproximation`
- `DifferentialGeometry.Topology.Engulfing.Local.Obstacle.LocalObstacleAttachmentPreparation`
- `DifferentialGeometry.Topology.Engulfing.Local.Obstacle.LocalObstacleChartSetup`
- `DifferentialGeometry.Topology.Engulfing.Local.Obstacle.LocalObstacleComparison`
- `DifferentialGeometry.Topology.Engulfing.Local.Obstacle.LocalObstacleInnerGeometry`
- `DifferentialGeometry.Topology.Engulfing.Local.Obstacle.LocalObstacleInnerModel`
- `DifferentialGeometry.Topology.Engulfing.Local.Obstacle.LocalObstaclePreparation`
- `DifferentialGeometry.Topology.Engulfing.Local.Obstacle.LocalObstaclePullbackSetup`
- `DifferentialGeometry.Topology.Engulfing.MapEngulfingSequence`
- `DifferentialGeometry.Topology.Engulfing.Newman.Data.NewmanChartRefinement`
- `DifferentialGeometry.Topology.Engulfing.Newman.Data.NewmanGlobalData`
- `DifferentialGeometry.Topology.Engulfing.Newman.Data.NewmanLocalData`
- `DifferentialGeometry.Topology.Engulfing.Newman.Induction.NewmanDimensionInduction`
- `DifferentialGeometry.Topology.Engulfing.Newman.Induction.NewmanInduction`
- `DifferentialGeometry.Topology.Engulfing.Newman.Induction.NewmanPreparation`
- `DifferentialGeometry.Topology.Engulfing.Newman.Induction.NewmanProblem`
- `DifferentialGeometry.Topology.Engulfing.Newman.Inner.NewmanInnerGeneralPosition`
- `DifferentialGeometry.Topology.Engulfing.Newman.Inner.NewmanInnerIteration`
- `DifferentialGeometry.Topology.Engulfing.Newman.Inner.NewmanInnerModel`
- `DifferentialGeometry.Topology.Engulfing.Newman.Inner.NewmanInnerPreparation`
- `DifferentialGeometry.Topology.Engulfing.Newman.Inner.NewmanInnerStep`
- `DifferentialGeometry.Topology.Engulfing.Newman.Membrane.NewmanAssignedCharts`
- `DifferentialGeometry.Topology.Engulfing.Newman.Membrane.NewmanExpansion`
- `DifferentialGeometry.Topology.Engulfing.Newman.Membrane.NewmanLocalAttachment`
- `DifferentialGeometry.Topology.Engulfing.Newman.Membrane.NewmanMembrane`
- `DifferentialGeometry.Topology.Engulfing.Newman.Membrane.NewmanMembraneAvoidance`
- `DifferentialGeometry.Topology.Engulfing.Newman.Membrane.NewmanMembraneIteration`
- `DifferentialGeometry.Topology.Engulfing.Newman.Membrane.NewmanMembranePreparation`
- `DifferentialGeometry.Topology.Engulfing.Newman.Membrane.NewmanRefinementTransport`
- `DifferentialGeometry.Topology.Engulfing.Newman.Protected.NewmanLocalSaturation`
- `DifferentialGeometry.Topology.Engulfing.Newman.Protected.NewmanProtectedComplex`
- `DifferentialGeometry.Topology.Engulfing.Newman.Protected.NewmanProtectedModel`
- `DifferentialGeometry.Topology.Engulfing.Newman.Protected.NewmanProtectedStep`
- `DifferentialGeometry.Topology.Engulfing.Newman.Protected.NewmanQuotient`
- `DifferentialGeometry.Topology.Engulfing.Newman.Protected.NewmanQuotientData`
- `DifferentialGeometry.Topology.Engulfing.Newman.Step.NewmanLocalStep`
- `DifferentialGeometry.Topology.Engulfing.Newman.Step.NewmanPartialChartStep`
- `DifferentialGeometry.Topology.Engulfing.Newman.Step.NewmanPreparedAttachment`
- `DifferentialGeometry.Topology.Engulfing.NewmanTheorem`
- `DifferentialGeometry.Topology.Engulfing.Obstacle.Approximation.ObstacleApproximation`
- `DifferentialGeometry.Topology.Engulfing.Obstacle.Approximation.ObstacleExpansionApproximation`
- `DifferentialGeometry.Topology.Engulfing.Obstacle.Approximation.ObstacleGeneralPosition`
- `DifferentialGeometry.Topology.Engulfing.Obstacle.Approximation.ObstacleStellarApproximation`
- `DifferentialGeometry.Topology.Engulfing.Obstacle.Augmentation.ObstacleAugmentation`
- `DifferentialGeometry.Topology.Engulfing.Obstacle.Augmentation.ObstacleExpansionCompatibility`
- `DifferentialGeometry.Topology.Engulfing.Obstacle.Augmentation.ObstacleExpansionPullback`
- `DifferentialGeometry.Topology.Engulfing.Obstacle.Augmentation.ObstacleRefinement`
- `DifferentialGeometry.Topology.Engulfing.Obstacle.Augmentation.ObstacleSharedFaces`
- `DifferentialGeometry.Topology.Engulfing.Obstacle.Augmentation.ObstacleSourceSubdivision`
- `DifferentialGeometry.Topology.Engulfing.Obstacle.Pullback.ObstacleFaceOscillation`
- `DifferentialGeometry.Topology.Engulfing.Obstacle.Pullback.ObstacleFiniteGPModel`
- `DifferentialGeometry.Topology.Engulfing.Obstacle.Pullback.ObstacleInnerObstacle`
- `DifferentialGeometry.Topology.Engulfing.Obstacle.Pullback.ObstaclePullbackIntersections`
- `DifferentialGeometry.Topology.Engulfing.Obstacle.Pullback.ObstaclePullbackModel`
- `DifferentialGeometry.Topology.Engulfing.Obstacle.Pullback.ObstacleRawComplex`
- `DifferentialGeometry.Topology.Engulfing.Prism.Prism`
- `DifferentialGeometry.Topology.Engulfing.Prism.PrismColumns`
- `DifferentialGeometry.Topology.Engulfing.Prism.SemicontinuousPrism`
- `DifferentialGeometry.Topology.Engulfing.Prism.Stretch`
- `DifferentialGeometry.Topology.Engulfing.Prism.TransversePrism`
- `DifferentialGeometry.Topology.Engulfing.Prism.TransverseSemicontinuousPrism`
- `DifferentialGeometry.Topology.Engulfing.ProtectedPolyhedron`
- `DifferentialGeometry.Topology.Engulfing.Simplex.AdjoinSimplex`
- `DifferentialGeometry.Topology.Engulfing.Simplex.Columns.ColumnPolyhedron`
- `DifferentialGeometry.Topology.Engulfing.Simplex.Columns.ColumnPreimage`
- `DifferentialGeometry.Topology.Engulfing.Simplex.Columns.ExceptionalEngulfing`
- `DifferentialGeometry.Topology.Engulfing.Simplex.Columns.ExceptionalIntersection`
- `DifferentialGeometry.Topology.Engulfing.Simplex.Columns.ExceptionalSubsets`
- `DifferentialGeometry.Topology.Engulfing.Simplex.Columns.NewmanExceptionalColumns`
- `DifferentialGeometry.Topology.Engulfing.Simplex.ConeAttachment`
- `DifferentialGeometry.Topology.Engulfing.Simplex.PartialChartEngulfing`
- `DifferentialGeometry.Topology.Engulfing.Simplex.SimplexEngulfing`
- `DifferentialGeometry.Topology.Engulfing.Simplex.SimplexEngulfingChart`
- `DifferentialGeometry.Topology.Engulfing.Simplex.SimplexMembrane`
- `DifferentialGeometry.Topology.Engulfing.Simplex.SimplexPrism`
- `DifferentialGeometry.Topology.Engulfing.Simplex.SimplexPrismTransport`
- `DifferentialGeometry.Topology.Equicontinuity`
- `DifferentialGeometry.Topology.Handle.Gluing`
- `DifferentialGeometry.Topology.Homology.Punctures.PuncturedFilling`
- `DifferentialGeometry.Topology.Manifold.Coincidences`
- `DifferentialGeometry.Topology.Manifold.ContMDiff.Interior`
- `DifferentialGeometry.Topology.Manifold.GeneralPosition.HigherPushOff`
- `DifferentialGeometry.Topology.Manifold.GeneralPosition.OpenChartComplement`
- `DifferentialGeometry.Topology.Manifold.GeneralPosition.PuncturedCellConnectivity`
- `DifferentialGeometry.Topology.Manifold.HalfSpaceExtension`
- `DifferentialGeometry.Topology.Manifold.Homeomorph.Transport`
- `DifferentialGeometry.Topology.Manifold.InteriorCoordinates`
- `DifferentialGeometry.Topology.Manifold.IntervalReflection`
- `DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open`
- `DifferentialGeometry.Topology.Manifold.LocalExtrema`
- `DifferentialGeometry.Topology.Manifold.MFDeriv.Interior`
- `DifferentialGeometry.Topology.Manifold.MapPerturbation`
- `DifferentialGeometry.Topology.Manifold.OrientationChartTransition`
- `DifferentialGeometry.Topology.Manifold.OrientationLinearVariation`
- `DifferentialGeometry.Topology.Manifold.OrientationTransport`
- `DifferentialGeometry.Topology.Manifold.OrientationTransportVariation`
- `DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Opens`
- `DifferentialGeometry.Topology.Manifold.ProductBoundaryExtension`
- `DifferentialGeometry.Topology.Manifold.RegularLevel.HalfSpaceSlice`
- `DifferentialGeometry.Topology.Manifold.RegularLevel.HalfSpaceSliceCharts`
- `DifferentialGeometry.Topology.Manifold.RegularZero.Atlas`
- `DifferentialGeometry.Topology.Manifold.RegularZero.Tangent`
- `DifferentialGeometry.Topology.Manifold.Sard`
- `DifferentialGeometry.Topology.Manifold.SmoothMapDifferentialCoordinates`
- `DifferentialGeometry.Topology.Manifold.SmoothOrientation`
- `DifferentialGeometry.Topology.Manifold.SmoothOrientationComparison`
- `DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible`
- `DifferentialGeometry.Topology.Manifold.SmoothOrientationComposition`
- `DifferentialGeometry.Topology.Manifold.SmoothOrientationLocal`
- `DifferentialGeometry.Topology.Manifold.SmoothOrientationOpen`
- `DifferentialGeometry.Topology.Manifold.SmoothOrientationPullback`
- `DifferentialGeometry.Topology.Manifold.TransversePerturbation`
- `DifferentialGeometry.Topology.Morse.Attachment.ManifoldHandle`
- `DifferentialGeometry.Topology.Morse.Attachment.ModelCell`
- `DifferentialGeometry.Topology.Morse.Attachment.ModelHandle`
- `DifferentialGeometry.Topology.Morse.Attachment.ModifiedSublevel`
- `DifferentialGeometry.Topology.Morse.CriticalFinite`
- `DifferentialGeometry.Topology.Morse.CriticalImageNull`
- `DifferentialGeometry.Topology.Morse.CriticalPoint`
- `DifferentialGeometry.Topology.Morse.HessianNaturality`
- `DifferentialGeometry.Topology.Morse.InteriorRestriction`
- `DifferentialGeometry.Topology.Morse.ModelTransport`
- `DifferentialGeometry.Topology.Morse.NormalForm.Derivative`
- `DifferentialGeometry.Topology.Morse.NormalForm.Euclidean`
- `DifferentialGeometry.Topology.Morse.NormalForm.Manifold`
- `DifferentialGeometry.Topology.Morse.Rearrangement.DistinctValues`
- `DifferentialGeometry.Topology.Morse.Rearrangement.MonotoneShift`
- `DifferentialGeometry.Topology.Morse.Rearrangement.Rearrange`
- `DifferentialGeometry.Topology.Morse.Rearrangement.Swap`
- `DifferentialGeometry.Topology.Morse.Rearrangement.Transversality`
- `DifferentialGeometry.Topology.Morse.RegularLevel.DirectionalField`
- `DifferentialGeometry.Topology.Morse.RegularLevel.Flow`
- `DifferentialGeometry.Topology.Morse.RegularLevel.NoCriticalValues`
- `DifferentialGeometry.Topology.Morse.RegularLevel.Sublevel`
- `DifferentialGeometry.Topology.Morse.RegularLevel.VectorField`
- `DifferentialGeometry.Topology.Morse.RegularZeroAtlas`
- `DifferentialGeometry.Topology.Morse.RegularZeroCoordinates`
- `DifferentialGeometry.Topology.Morse.RegularZeroTangent`
- `DifferentialGeometry.Topology.Morse.RelativeApproximation`
- `DifferentialGeometry.Topology.Morse.RelativePerturbation`
- `DifferentialGeometry.Topology.Morse.RelativePerturbationAvoidance`
- `DifferentialGeometry.Topology.Morse.RelativePerturbationChart`
- `DifferentialGeometry.Topology.Morse.RelativePerturbationDifferential`
- `DifferentialGeometry.Topology.Morse.RelativePerturbationFamily`
- `DifferentialGeometry.Topology.Morse.RelativePerturbationHessian`
- `DifferentialGeometry.Topology.Morse.RelativePerturbationManifold`
- `DifferentialGeometry.Topology.Morse.RelativePerturbationMorse`
- `DifferentialGeometry.Topology.Morse.RelativePerturbationPositive`
- `DifferentialGeometry.Topology.Morse.RelativePerturbationZeroLocus`
- `DifferentialGeometry.Topology.Morse.SmoothMorseChart`
- `DifferentialGeometry.Topology.Morse.SmoothNormalForm`
- `DifferentialGeometry.Topology.Morse.Strip.Foundations.CriticalFinite`
- `DifferentialGeometry.Topology.Morse.Strip.Foundations.GradientLike`
- `DifferentialGeometry.Topology.Morse.Strip.Foundations.ModelField`
- `DifferentialGeometry.Topology.Morse.Strip.Foundations.RelativePerturbation`
- `DifferentialGeometry.Topology.Morse.Strip.StripFlow`
- `DifferentialGeometry.Topology.Morse.Strip.TrajectoryCutoff`
- `DifferentialGeometry.Topology.Order.SemicontinuousInsertion.Insertion`
- `DifferentialGeometry.Topology.Order.SemicontinuousInsertion.WeakInsertion`
- `DifferentialGeometry.Topology.PiecewiseLinear.Approximation.OptimalMap`
- `DifferentialGeometry.Topology.PiecewiseLinear.Approximation.Perturbation.PiecewiseAffineLipschitz`
- `DifferentialGeometry.Topology.PiecewiseLinear.Approximation.Perturbation.SmallPerturbation`
- `DifferentialGeometry.Topology.PiecewiseLinear.Approximation.Perturbation.VertexPerturbation`
- `DifferentialGeometry.Topology.PiecewiseLinear.Approximation.PiecewiseApproximation`
- `DifferentialGeometry.Topology.PiecewiseLinear.Approximation.RelativeApproximation`
- `DifferentialGeometry.Topology.PiecewiseLinear.Approximation.RelativeBarycentricApproximation`
- `DifferentialGeometry.Topology.PiecewiseLinear.Approximation.RelativeEmbedding`
- `DifferentialGeometry.Topology.PiecewiseLinear.Approximation.RelativeStellarApproximation`
- `DifferentialGeometry.Topology.PiecewiseLinear.Polyhedral.Geometry.DisjointGeometricUnion`
- `DifferentialGeometry.Topology.PiecewiseLinear.Polyhedral.Geometry.EnclosingSimplex`
- `DifferentialGeometry.Topology.PiecewiseLinear.Polyhedral.Geometry.FinitePolyhedra`
- `DifferentialGeometry.Topology.PiecewiseLinear.Polyhedral.Geometry.PolyhedralIntersection`
- `DifferentialGeometry.Topology.PiecewiseLinear.Polyhedral.Geometry.SegmentThickening`
- `DifferentialGeometry.Topology.PiecewiseLinear.Polyhedral.Geometry.SimplexInequalities`
- `DifferentialGeometry.Topology.PiecewiseLinear.Polyhedral.Maps.CompatibleSimplicialImage`
- `DifferentialGeometry.Topology.PiecewiseLinear.Polyhedral.Maps.PLSubcomplexExtension`
- `DifferentialGeometry.Topology.PiecewiseLinear.Polyhedral.Maps.PiecewiseLinear`
- `DifferentialGeometry.Topology.PiecewiseLinear.Polyhedral.Maps.PolyhedralMap`
- `DifferentialGeometry.Topology.PiecewiseLinear.Polyhedral.Maps.SimplicialPullback`
- `DifferentialGeometry.Topology.PiecewiseLinear.Polyhedral.Maps.SimplicialVertexMap`
- `DifferentialGeometry.Topology.PiecewiseLinear.Polyhedral.Quotient.GeometricPolyhedralQuotient`
- `DifferentialGeometry.Topology.PiecewiseLinear.Polyhedral.Quotient.GeometricQuotientSubdivision`
- `DifferentialGeometry.Topology.PiecewiseLinear.Polyhedral.Quotient.LocalGeometricQuotient`
- `DifferentialGeometry.Topology.PiecewiseLinear.Polyhedral.Quotient.PolyhedralQuotient`
- `DifferentialGeometry.Topology.PiecewiseLinear.Polyhedral.Quotient.RealizedPolyhedralQuotient`
- `DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Coordinates.BarycentricChain`
- `DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Coordinates.BarycentricChainWeights`
- `DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Coordinates.BarycentricMesh`
- `DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Coordinates.BarycentricWeights`
- `DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.BarycentricComplexSubdivision`
- `DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.BarycentricCoverage`
- `DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.BarycentricGeometric`
- `DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.BarycentricRestriction`
- `DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.BarycentricSubcomplex`
- `DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.BarycentricSubdivision`
- `DifferentialGeometry.Topology.SimplicialComplex.Barycentric.Subdivision.FineSubdivision`
- `DifferentialGeometry.Topology.SimplicialComplex.Expansion.ElementaryCollapse`
- `DifferentialGeometry.Topology.SimplicialComplex.Expansion.ExpansionImageRefinement`
- `DifferentialGeometry.Topology.SimplicialComplex.Expansion.ExpansionTransport`
- `DifferentialGeometry.Topology.SimplicialComplex.Expansion.PrincipalFaces`
- `DifferentialGeometry.Topology.SimplicialComplex.Expansion.SimplexAttachmentModel`
- `DifferentialGeometry.Topology.SimplicialComplex.Expansion.SkeletalStages`
- `DifferentialGeometry.Topology.SimplicialComplex.Expansion.StellarCollapse`
- `DifferentialGeometry.Topology.SimplicialComplex.Realization.BarycentricRealization`
- `DifferentialGeometry.Topology.SimplicialComplex.Realization.GeometricRealization`
- `DifferentialGeometry.Topology.SimplicialComplex.Realization.SimplicialGluing`
- `DifferentialGeometry.Topology.SimplicialComplex.Realization.StandardRealizationCoordinates`
- `DifferentialGeometry.Topology.SimplicialComplex.Refinement.CommonTriangulation`
- `DifferentialGeometry.Topology.SimplicialComplex.Refinement.InverseSubdivision`
- `DifferentialGeometry.Topology.SimplicialComplex.Refinement.RefinementRestriction`
- `DifferentialGeometry.Topology.SimplicialComplex.Refinement.RefinementSupport`
- `DifferentialGeometry.Topology.SimplicialComplex.Refinement.RelativeTriangulation`
- `DifferentialGeometry.Topology.SimplicialComplex.Refinement.RelativeTriangulationExistence`
- `DifferentialGeometry.Topology.SimplicialComplex.Refinement.RelativeTriangulationExtension`
- `DifferentialGeometry.Topology.SimplicialComplex.Refinement.RelativeTriangulationInduction`
- `DifferentialGeometry.Topology.SimplicialComplex.Stellar.GridSubdivision`
- `DifferentialGeometry.Topology.SimplicialComplex.Stellar.HyperplaneCut`
- `DifferentialGeometry.Topology.SimplicialComplex.Stellar.HyperplaneRestriction`
- `DifferentialGeometry.Topology.SimplicialComplex.Stellar.StellarCommonRefinement`
- `DifferentialGeometry.Topology.SimplicialComplex.Stellar.StellarEdge`
- `DifferentialGeometry.Topology.SimplicialComplex.Stellar.StellarEdgeCoverage`
- `DifferentialGeometry.Topology.SimplicialComplex.Stellar.StellarEdgeWeights`
- `DifferentialGeometry.Topology.SimplicialComplex.Stellar.StellarInvariantSubdivision`
- `DifferentialGeometry.Topology.SimplicialComplex.Subcomplex.ExpansionSubcomplexNeighborhood`
- `DifferentialGeometry.Topology.SimplicialComplex.Subcomplex.SubcomplexInterior`
- `DifferentialGeometry.Topology.SimplicialComplex.Subcomplex.SubcomplexNeighborhood`
- `DifferentialGeometry.Topology.SimplicialComplex.Subcomplex.SubcomplexSpaces`
- `DifferentialGeometry.Topology.SimplicialComplex.Subcomplex.SubcomplexUnion`
- `DifferentialGeometry.Topology.SimplicialComplex.Weights.DualSkeleton`
- `DifferentialGeometry.Topology.Sphere.SphereHigherConnectivity`
- `Mathlib.AlgebraicTopology.Quasicategory.Basic`
- `Mathlib.AlgebraicTopology.Quasicategory.TwoTruncated`
- `Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory`
- `Mathlib.AlgebraicTopology.SimplicialObject.Coskeletal`
- `Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic`
- `Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.IsUniquelyCodimOneFace`
- `Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Op`
- `Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Pairing`
- `Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PairingCore`
- `Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct`
- `Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Rank`
- `Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RankNat`
- `Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RelativeCellComplex`
- `Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.UnionProd`
- `Mathlib.AlgebraicTopology.SimplicialSet.Coskeletal`
- `Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits`
- `Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd`
- `Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Basic`
- `Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat`
- `Mathlib.AlgebraicTopology.SimplicialSet.Nonsingular`
- `Mathlib.AlgebraicTopology.SimplicialSet.Path`
- `Mathlib.AlgebraicTopology.SimplicialSet.Presentable`
- `Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct`
- `Mathlib.AlgebraicTopology.SimplicialSet.RegularEpi`
- `Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal`
- `Mathlib.Analysis.Convex.Caratheodory`
- `Mathlib.Analysis.Convex.Radon`
- `Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion`
- `Mathlib.Analysis.Convex.TotallyBounded`
- `Mathlib.Analysis.LocallyConvex.AbsConvex`
- `Mathlib.CategoryTheory.Adjunction.ParametrizedLimits`
- `Mathlib.CategoryTheory.Category.Cat.Terminal`
- `Mathlib.CategoryTheory.Category.Quiv`
- `Mathlib.CategoryTheory.Category.ReflQuiv`
- `Mathlib.CategoryTheory.Comma.CardinalArrow`
- `Mathlib.CategoryTheory.Enriched.Basic`
- `Mathlib.CategoryTheory.ExtremalEpi`
- `Mathlib.CategoryTheory.Functor.FunctorHom`
- `Mathlib.CategoryTheory.Functor.KanExtension.Dense`
- `Mathlib.CategoryTheory.Functor.KanExtension.DenseAt`
- `Mathlib.CategoryTheory.Functor.RegularEpi`
- `Mathlib.CategoryTheory.Generator.Presheaf`
- `Mathlib.CategoryTheory.Generator.StrongGenerator`
- `Mathlib.CategoryTheory.Groupoid.FreeGroupoid`
- `Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory`
- `Mathlib.CategoryTheory.IsoCat`
- `Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction`
- `Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant`
- `Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks`
- `Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj`
- `Mathlib.CategoryTheory.Localization.Construction`
- `Mathlib.CategoryTheory.Localization.Predicate`
- `Mathlib.CategoryTheory.Monoidal.Braided.PushoutObjObj`
- `Mathlib.CategoryTheory.Monoidal.Center`
- `Mathlib.CategoryTheory.Monoidal.Closed.Braided`
- `Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes`
- `Mathlib.CategoryTheory.Monoidal.Limits.Shapes.Pullback`
- `Mathlib.CategoryTheory.Monoidal.PushoutProduct`
- `Mathlib.CategoryTheory.Monoidal.Types.Coyoneda`
- `Mathlib.CategoryTheory.MorphismProperty.IsInvertedBy`
- `Mathlib.CategoryTheory.MorphismProperty.IsSmall`
- `Mathlib.CategoryTheory.ObjectProperty.ColimitsCardinalClosure`
- `Mathlib.CategoryTheory.ObjectProperty.ColimitsClosure`
- `Mathlib.CategoryTheory.ObjectProperty.LimitsClosure`
- `Mathlib.CategoryTheory.PathCategory.MorphismProperty`
- `Mathlib.CategoryTheory.Presentable.Basic`
- `Mathlib.CategoryTheory.Presentable.CardinalFilteredPresentation`
- `Mathlib.CategoryTheory.Presentable.Finite`
- `Mathlib.CategoryTheory.Presentable.IsCardinalFiltered`
- `Mathlib.CategoryTheory.Presentable.Limits`
- `Mathlib.CategoryTheory.Presentable.LocallyPresentable`
- `Mathlib.CategoryTheory.Presentable.Presheaf`
- `Mathlib.CategoryTheory.Presentable.Retracts`
- `Mathlib.CategoryTheory.Presentable.StrongGenerator`
- `Mathlib.CategoryTheory.SmallObject.Basic`
- `Mathlib.CategoryTheory.SmallObject.Construction`
- `Mathlib.CategoryTheory.SmallObject.IsCardinalForSmallObjectArgument`
- `Mathlib.CategoryTheory.SmallObject.Iteration.Basic`
- `Mathlib.CategoryTheory.SmallObject.Iteration.ExtendToSucc`
- `Mathlib.CategoryTheory.SmallObject.Iteration.FunctorOfCocone`
- `Mathlib.CategoryTheory.SmallObject.Iteration.Nonempty`
- `Mathlib.CategoryTheory.SmallObject.TransfiniteIteration`
- `Mathlib.CategoryTheory.SmallRepresentatives`
- `Mathlib.Combinatorics.Quiver.ReflQuiver`
- `Mathlib.Dynamics.OmegaLimit`
- `Mathlib.Geometry.Manifold.VectorBundle.Pullback`
- `Mathlib.LinearAlgebra.CrossProduct`
- `Mathlib.Order.TransfiniteIteration`
- `Mathlib.SetTheory.Cardinal.HasCardinalLT`
- `Mathlib.Topology.FiberBundle.IsHomeomorphicTrivialBundle`
- `Mathlib.Topology.Order.NhdsSet`
- `Mathlib.Topology.Semicontinuity.Michael`
- `Mathlib.Topology.Separation.PerfectlyNormal`
### missing_actual
- `DifferentialGeometry.Topology.BicollaredComplement`
- `DifferentialGeometry.Topology.ClosedBallImage`
- `DifferentialGeometry.Topology.Homeomorph.JordanAnnulus`
- `DifferentialGeometry.Topology.Homology.Local.OpenGenerator`
- `DifferentialGeometry.Topology.LocalDegree.AffineCoordinate`
- `DifferentialGeometry.Topology.LocalDegree.BoundaryHomotopy`
- `DifferentialGeometry.Topology.LocalDegree.BoundaryTraceOrientation`
- `DifferentialGeometry.Topology.LocalDegree.CompactSupportOrientation`
- `DifferentialGeometry.Topology.LocalDegree.EmbeddingComposition`
- `DifferentialGeometry.Topology.LocalDegree.EmbeddingParity`
- `DifferentialGeometry.Topology.LocalDegree.EmbeddingTranslation`
- `DifferentialGeometry.Topology.LocalDegree.HalfSpace`
- `DifferentialGeometry.Topology.LocalDegree.HalfSpaceOpen`
- `DifferentialGeometry.Topology.LocalDegree.InjectiveCarrierSign`
- `DifferentialGeometry.Topology.LocalDegree.InjectiveDeterminantSign`
- `DifferentialGeometry.Topology.LocalDegree.InjectiveOrientationCharacter`
- `DifferentialGeometry.Topology.LocalDegree.InjectiveRelativeIso`
- `DifferentialGeometry.Topology.LocalDegree.InjectiveUnit`
- `DifferentialGeometry.Topology.LocalDegree.OpenDomain`
- `DifferentialGeometry.Topology.LocalDegree.Product`
- `DifferentialGeometry.Topology.LocalDegree.Product.Geometry`
- `DifferentialGeometry.Topology.LocalDegree.Product.Negative`
- `DifferentialGeometry.Topology.LocalDegree.SphereMapHomotopy`
- `DifferentialGeometry.Topology.LocalDegree.SphereMapParameter`
- `DifferentialGeometry.Topology.LocalDegree.SphereSuspension`
- `DifferentialGeometry.Topology.LocalDegree.SphereSuspension.Geometry`
- `DifferentialGeometry.Topology.Manifold.BicollarComponents`
- `DifferentialGeometry.Topology.OpenEmbeddingFrontier`
- `DifferentialGeometry.Topology.PlanarJordan.ClosedInterior`
- `DifferentialGeometry.Topology.PlanarJordan.DiskUnion`
- `DifferentialGeometry.Topology.PlanarJordan.RegionRecognition`
- `DifferentialGeometry.Topology.VanKampen.CoverCycle`
- `DifferentialGeometry.Topology.VanKampen.TwoSidedCollarSeparation`
- `Mathlib.Analysis.Real.OfDigits`
- `Mathlib.Topology.Instances.CantorSet`

## Plan and evidence boundary

Build one local, per-file symlink union of the effective family objects. Initially retain ideal objects for overlapping modules and fill missing modules from the actual family. Copy no accepted Lean source and build no accepted object unless the import test proves a rebuild necessary. Further reachable conflicts and the measured joint result will be appended after the test.

## Additional exact conflicts across the four inventories

The full per-module comparison (all package names, not only Mathlib/DG) found 59 names whose selected objects have different bytes between at least two environments. This includes historical generic audit/probe names that may be unreachable from Joint. The complete candidates and hashes are in `environment/selection_conflicts.json`. These are candidate conflicts, not a rebuild list.

- `ActualAttachingNormalFraming`
- `ActualBeltNormalFraming`
- `ActualCapControl`
- `ActualContinuousNormalFrames`
- `ActualCoreRelative`
- `ActualJointHandleObstacles`
- `ActualNativeClusterComparisons`
- `ActualProductConsumer`
- `ActualProperCobordism`
- `ActualProperEquivalence`
- `ActualWPackage`
- `Audit`
- `AuditCP2`
- `AuditCP3`
- `CappedBoundary`
- `CappedEndTransfer`
- `CappedMaps`
- `Check`
- `ClockAudit`
- `Contract`
- `CoreBoundaryMaps`
- `CoreCollarAbsorption`
- `CrossCompositions`
- `CrossSpaceMaps`
- `EuclideanHomotopyExtension`
- `MappingCylinderRelative`
- `Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ActualOpenChart`
- `Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.DerivedHandleLink`
- `Probe`
- `ProperCoreExtension`
- `ProperEndTransport`
- `ProperEquivalence`
- `ProperHomotopyControl`
- `QuotientComparison`
- `StandardCapEnds`
- `StandardCappedCylinder`
- `TailInversion`
- `TypePrint`

## Final union selection and measured result

The final environment is `environment/unified.json`. It selects individual existing object files through a complete local symlink union. Default priority is ideal, adapter, actual, terminal. Only these five actual-side object selections override the ideal inventory; these names occur in the original actual/terminal dependency closure but not in either original ideal closure:

- `ActualNativeClusterComparisons`
- `ActualWPackage`
- `CappedBoundary`
- `CappedEndTransfer`
- `Contract`

The legacy actual-side replacement objects lead to canonical namespaced modules instead of importing duplicate legacy definitions. This resolves the observed `ProperCoreExtension` / `Poincare4D.Freedman.Proper.ProperCoreExtension` duplicate declaration without rebuilding. The ideal-only `QuotientComparison` is retained from the ideal family: the actual environment has an unrelated module with that generic name, which is not reachable from its required roots.

All 21 conflicting DG objects select the ideal/canonical stable435 variants. The joint test accepts this selection. No accepted object was rebuilt.

Final `dev/probe/Joint.lean`: **exit 0**, receipt `dev/probe/runs/joint-003.json`; 3.615 seconds, 4,179,952 KiB peak RSS. Both required #checks print their original target types. The exact timing is in the receipt.

`check_unified.py`: **exit 0**; 9211 reachable modules, 43 modules resolving to a different physical file, 21 with different bytes, **0 unexpected byte differences**. The 21 byte differences are exactly the DG conflicts listed above. Every listed module is attributed to its original root family/families. Full paths, physical paths, hashes, family flags and imports are in `environment/reachable_resolution.json`; stdout is retained in `build/check_unified-final.log`.

### Exact different-file / identical-byte selections

The following additional 22 modules have different physical object files with identical SHA256 bytes. They are flagged rather than silently treated as the same file. Both original actual and terminal families select the other byte-identical file. Symlink aliases resolving to the same physical file are not counted as file changes.

- `ActualClusterScales`
- `ActualCriticalClusters`
- `ActualNativeRoundedAttachments`
- `CappedComparisonEnds`
- `CappedRoundingGeometry`
- `ClusterCompleteFlow`
- `ClusterEndpointHomeomorph`
- `ClusterLocalRegularity`
- `ClusterOriginalUpper`
- `ClusterScalarTraces`
- `ClusterTimeTracking`
- `FiniteAggregateComparison`
- `JointRoundedAttachments`
- `JointRoundingSupports`
- `NativeClusterFields`
- `NativeClusterGeometry`
- `NativeClusterSuspension`
- `NativeComparisonFamily`
- `NativeRoundedAdjunction`
- `NativeRoundingData`
- `NativeRoundingParameters`
- `UniformClusterRounding`

### Attempt history and evidence boundary

`joint-001` failed with the duplicate legacy/canonical ProperCoreExtension declaration. `joint-002` passed with broader legacy-name overrides; these were narrowed after the graph audit to preserve the ideal-only QuotientComparison. `joint-003` is the final successful configuration. Earlier union/configuration and resolution reports are retained with `-ideal-first` or `-broad-overrides` suffixes.

An additional `JointReferences.lean` probe prints both theorem axiom sets as exactly `[propext, Classical.choice, Quot.sound]` and checks the ideal quotient comparison declaration. Its extra full-environment reference scan reports four absent legacy smoothing constants; this stricter check is not the requested joint-import criterion. The original terminal-family comparison and exact limitation are recorded in HANDOFF.md. No proof source has been changed to address that inherited issue.
