import NativeWhitneyDiskMiddleTubeCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology

namespace Poincare4D.ActualNativeWhitneyMiddleTubeChart
open ManifoldRelativeImmersion (IPlane JFour)
open ActualOriginalResidualNormalTubes (FullDiskNormalFamily SubcoreTube)

/-- Exact source and smooth inverse of the SAME tube, with its true horizontal tangent directions. -/
def nativeWhitneyMiddleTubeChartTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S K W : Set ℂ) (U : Set X) (ρ : ℝ)
    (F : FullDiskNormalFamily d S) (D : SubcoreTube F K U),
    IsOpen W → W ⊆ D.base → 0 < ρ → ρ ≤ D.radius →
    let A := W ×ˢ ball (0:ℂ) ρ
    ∃ Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour (ℂ × ℂ) X ∞,
      Φ.source = A ∧ Φ.target = F.H '' A ∧ (Φ : (ℂ × ℂ) → X) = F.H ∧
      (∀ z ∈ W, Φ (z,0) = d z ∧ Φ.symm (d z) = (z,0)) ∧
      ∀ z ∈ W, ∀ v : TangentSpace JFour (d z),
        (mfderiv JFour (IPlane.prod IPlane) Φ.symm (d z) v).2 = 0 ↔
          v ∈ LinearMap.range (mfderiv IPlane JFour d z).toLinearMap

end Poincare4D.ActualNativeWhitneyMiddleTubeChart
#print axioms Poincare4D.ActualNativeWhitneyMiddleTubeChart.nativeWhitneyMiddleTubeChartTarget
