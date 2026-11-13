import HCCollar
import HTCollar
import HTEquivalence
import HCFlow
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
#print oneTangentSpaceIcc
example (w w' : W U) : (openSubtypePartialDiffeomorph nativeModel (CappedBoundary.cappedOpen U) ⟨w⟩) w' = w'.val := rfl
example (u : EuclideanSpace ℝ (Fin 1)) : u = (u 0) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := by
  ext i; fin_cases i; simp
example (t : unitInterval) : oneTangentSpaceIcc t = (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := by
  ext i; fin_cases i; simp [oneTangentSpaceIcc]
end Poincare4D.H1.Handle
