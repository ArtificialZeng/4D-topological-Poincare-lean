import H1HandleReduce
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
def fc {k : ℕ} (x : Disk k) : ℝ := if h : 0 < k then x ⟨0, h⟩ else 0
example (k : ℕ) (h : 0 < k) : Disk k := EuclideanSpace.single ⟨0, h⟩ (1 : ℝ)
def NT (v : Euclidean4 × EuclideanSpace ℝ (Fin 1)) (w : W U) : Prop :=
  ∀ p : P, bottom (U : Set P) p = w → v ∉ range (mfderiv 𝓘(ℝ,Euclidean4) nativeModel (bottom (U : Set P)) p)
def NT' (v : Euclidean4 × EuclideanSpace ℝ (Fin 1)) (w : W U) : Prop :=
  ∀ u : U, top (U : Set P) u = w → v ∉ range (mfderiv 𝓘(ℝ,Euclidean4) nativeModel (top (U : Set P)) u)
example (k : ℕ) (core : Disk k → W U) (x v : Disk k) : Prop := NT (U := U) (mfderiv 𝓘(ℝ, Disk k) nativeModel core x v) (core x)
abbrev MS (k : ℕ) := Disk k × Disk (5 - k)
example (k : ℕ) (f : MS k → W U) (s : Set (MS k)) : Prop := ContMDiffOn 𝓘(ℝ, MS k) nativeModel ∞ f s
example (k : ℕ) (f : MS k → W U) (s : Set (MS k)) (w : MS k) : Prop :=
  Injective (mfderivWithin 𝓘(ℝ, MS k) nativeModel f s w)
#check @Real.smoothTransition
example (w : MS 2) : ℝ := ‖w.1‖^2 - ‖w.2‖^2 - 1
example : Module.finrank ℝ (Disk (4 - 2) × ℝ) = 3 := by simp
end Poincare4D.H1.Handle
