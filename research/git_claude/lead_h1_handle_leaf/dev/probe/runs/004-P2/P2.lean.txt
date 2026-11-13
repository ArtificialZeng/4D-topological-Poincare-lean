import H1Target
import H1NeatLevel
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
abbrev Disk (k : ℕ) := EuclideanSpace ℝ (Fin k)
example : T2Space (W U) := inferInstance
example : RegularSpace (W U) := by
  haveI : LocallyCompactSpace (W U) := ActualImprovedCompactEndComponents.actual_locallyCompactSpace
  infer_instance
example (k : ℕ) (core : Disk k → W U) (x : Disk k) : Prop :=
  Injective (mfderiv 𝓘(ℝ, Disk k) nativeModel core x)
example (k : ℕ) (core : Disk k → W U) : Prop := ContMDiff 𝓘(ℝ, Disk k) nativeModel ∞ core
example : Set (W U) := range (bottom (U : Set P))
example (A : Set (W U)) : Type := C(unitInterval × A, W U)
end Poincare4D.H1.Handle
