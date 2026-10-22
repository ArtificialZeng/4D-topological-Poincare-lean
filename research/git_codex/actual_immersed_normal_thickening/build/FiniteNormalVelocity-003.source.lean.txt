import FinitePatchParameterJet
import Mathlib.Algebra.BigOperators.Fin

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

/-- Actual chart-coordinate parameters for a prescribed native tangent
velocity. This definition alone makes no claim of smooth dependence on y. -/
def nativeNormalParameters
    (e : Fin n → PartialDiffeomorph JFour ICoord X Ambient ∞) (y : X)
    (N : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) : ℂ →L[ℝ] Parameters n :=
  ContinuousLinearMap.pi (fun i => -(show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from
    mfderiv JFour ICoord (e i) y).comp N)

/-- For the SAME finite chart family, the actual coordinate choice cancels
the inverse-chart differential. The partition sum therefore gives precisely
the supplied native velocity, including at points outside inactive charts.
This is a derivative theorem, not a joint source-smoothness assertion. -/
theorem master_family_native_normal_first_jet
    (e : Fin n → PartialDiffeomorph JFour ICoord X Ambient ∞)
    (ρ : Fin n → ℂ → ℝ) (d : ℂ → X) (z : ℂ)
    (hchart : ∀ i, ρ i z ≠ 0 → d z ∈ (e i).source)
    (hsum : ∑ i, ρ i z = 1)
    (N : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) :
    HasMFDerivAt IPlane JFour
      (fun w => masterFamily e ρ d (nativeNormalParameters e (d z) N w) z) 0 N := by
  let B := nativeNormalParameters e (d z) N
  have hterm (i : Fin n) : (patchParameterVelocity e ρ d z i).comp B = (ρ i z) • N := by
    apply ContinuousLinearMap.ext
    intro a
    by_cases h : ρ i z = 0
    · change (-ρ i z) • _ = (ρ i z) • N a
      rw [h, neg_zero, zero_smul, zero_smul]
    · let D : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] Ambient :=
        (chartMDifferentiable (e i)).mfderiv (hchart i h)
      change (-ρ i z) • D.symm (-(D (N a))) = (ρ i z) • N a
      rw [map_neg, D.symm_apply_apply, neg_smul, smul_neg, neg_neg]
  have hsumjet : (((List.finRange n).map (patchParameterVelocity e ρ d z)).sum).comp B = N := by
    rw [← Fin.sum_univ_def]
    apply ContinuousLinearMap.ext
    intro a
    change (∑ i, patchParameterVelocity e ρ d z i) (B a) = N a
    simp only [ContinuousLinearMap.sum_apply]
    have ht (i : Fin n) : patchParameterVelocity e ρ d z i (B a) = (ρ i z) • N a :=
      congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) => L a) (hterm i)
    simp_rw [ht]
    rw [← Finset.sum_smul, hsum, one_smul]
  have hbase : HasMFDerivAt 𝓘(ℝ,Parameters n) JFour
      (fun v => orderedFamily e ρ d (List.finRange n) v z) (B 0)
      (((List.finRange n).map (patchParameterVelocity e ρ d z)).sum) := by
    rw [B.map_zero]
    exact ordered_family_parameter_first_jet e ρ d z hchart (List.finRange n)
  have hj := hbase.comp 0 B.hasMFDerivAt
  rw [hsumjet] at hj
  exact hj

end Poincare4D.ActualImmersedNormalThickening
