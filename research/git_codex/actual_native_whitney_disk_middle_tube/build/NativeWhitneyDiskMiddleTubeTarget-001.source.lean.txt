import FullDiskFreeFamilyCore
import Mathlib.Topology.LocalAtTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology

namespace Poincare4D.ActualNativeWhitneyDiskMiddleTube
open ManifoldRelativeImmersion (IPlane JFour)
open ActualOriginalResidualNormalTubes (FullDiskNormalFamily SubcoreTube)

/-- A true embedded tube in the selected room over the same trimmed disk arc,
with exact incidence against the entire original disk. -/
def nativeWhitneyDiskMiddleTubeTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (g : ℂ → X) (Δ : ℝ → ℂ) (R δ : ℝ) (V : Set X),
    0 < R → 0 < δ → δ < 1/2 →
    ContMDiff IPlane JFour ∞ g → Continuous Δ →
    (∀ z ∈ closedBall (0:ℂ) R, Injective (mfderiv IPlane JFour g z)) →
    (∀ z ∈ closedBall (0:ℂ) R, JFour.IsInteriorPoint (g z)) →
    let K := Δ '' Icc δ (1-δ)
    K ⊆ ball (0:ℂ) R → IsOpen V → g '' K ⊆ V →
    IsClosedEmbedding (V.restrictPreimage (fun y : closedBall (0:ℂ) R => g y.val)) →
    ∃ (F : FullDiskNormalFamily g (closedBall (0:ℂ) R)) (D : SubcoreTube F K V)
      (W : Set ℂ) (ρ : ℝ),
      IsOpen W ∧ K ⊆ W ∧ W ⊆ D.base ∩ ball (0:ℂ) R ∧ 0 < ρ ∧ ρ < D.radius ∧
      ContMDiffOn (IPlane.prod IPlane) JFour ∞ F.H (W ×ˢ ball (0:ℂ) ρ) ∧
      IsOpenEmbedding (fun p : W ×ˢ ball (0:ℂ) ρ => F.H p.val) ∧
      MapsTo F.H (W ×ˢ ball (0:ℂ) ρ) V ∧
      (∀ z ∈ W, F.H (z,0) = g z) ∧
      (∀ t ∈ Icc δ (1-δ), (Δ t,0) ∈ W ×ˢ ball (0:ℂ) ρ ∧ F.H (Δ t,0) = g (Δ t)) ∧
      ∀ p ∈ W ×ˢ ball (0:ℂ) ρ, F.H p ∈ g '' closedBall (0:ℂ) R ↔ p.2 = 0

end Poincare4D.ActualNativeWhitneyDiskMiddleTube
#print axioms Poincare4D.ActualNativeWhitneyDiskMiddleTube.nativeWhitneyDiskMiddleTubeTarget
