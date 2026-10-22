import FiniteNormalVelocity
import PointwiseNormalJetConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualImmersedNormalThickening
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionNormalFrame FiniteNativePatchFamily

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {n : ℕ}

theorem rawMasterNormalVelocityConsumer
    (e : Fin n → PartialDiffeomorph JFour ICoord X Ambient ∞)
    (ρ : Fin n → ℂ → ℝ) (d : ℂ → X) (z : ℂ)
    (hchart : ∀ i, ρ i z ≠ 0 → d z ∈ (e i).source)
    (hsum : ∑ i, ρ i z = 1)
    (N : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) :
    HasMFDerivAt IPlane JFour
      (fun w => masterFamily e ρ d (nativeNormalParameters e (d z) N w) z) 0 N :=
  master_family_native_normal_first_jet e ρ d z hchart hsum N

end Poincare4D.ActualImmersedNormalThickening

#print axioms Poincare4D.ActualImmersedNormalThickening.rawMasterNormalVelocityConsumer
