import JointNormalParameters
import NormalBlockEquivalence

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualImmersedNormalThickening
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionNormalFrame FiniteNativePatchFamily

theorem frameColumn_re_im {V : Type*} [AddCommGroup V] [Module ℝ V]
    (v : Fin 2 → V) (w : ℂ) : frameColumn v w = w.re • v 0 + w.im • v 1 := by
  have h0 : Complex.basisOneI.repr w 0 = w.re := congrFun (Complex.coe_basisOneI_repr w) 0
  have h1 : Complex.basisOneI.repr w 1 = w.im := congrFun (Complex.coe_basisOneI_repr w) 1
  rw [frameColumn_eq_sum,Fin.sum_univ_two,h0,h1]

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X] {n : ℕ}

def weightedCoordinateParameters
    (e : Fin n → PartialDiffeomorph JFour ICoord X Ambient ∞) (y : X)
    (φ : Fin n → ℝ) (N : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) :
    ℂ →L[ℝ] Parameters n :=
  ContinuousLinearMap.pi (fun i => (-φ i) • (show EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient from
    mfderiv JFour ICoord (e i) y).comp N)

theorem weighted_normal_parameters_eq_linear
    (d : ℂ → X) (v : Fin 2 → ∀ z : ℂ, TangentSpace JFour (d z))
    (e : Fin n → PartialDiffeomorph JFour ICoord X Ambient ∞)
    (φ : Fin n → ℂ → ℝ) (z w : ℂ) :
    weightedNormalParameters d v e φ (z,w) =
      weightedCoordinateParameters e (d z) (fun i => φ i z)
        (frameColumn (fun j => v j z)).toContinuousLinearMap w := by
  funext i
  let D : EuclideanSpace ℝ (Fin 4) →L[ℝ] Ambient := mfderiv JFour ICoord (e i) (d z)
  change -(w.re • (φ i z • D (v 0 z)) + w.im • (φ i z • D (v 1 z))) =
    (-φ i z) • D (frameColumn (fun j => v j z) w)
  rw [neg_smul,frameColumn_re_im,map_add,map_smul,map_smul,smul_add]
  congr 1
  congr 1 <;> apply smul_comm

/-- Actual vertical jet of the supported source-varying parameter construction.
The master cutoffs are q; the parameters contain φ. Thus the coefficient is
q_i*φ_i, and the equality-one condition yields sum φ_i rather than sum φ_i². -/
theorem weighted_master_normal_first_jet
    (d : ℂ → X) (v : Fin 2 → ∀ z : ℂ, TangentSpace JFour (d z))
    (e : Fin n → PartialDiffeomorph JFour ICoord X Ambient ∞)
    (φ q : Fin n → ℂ → ℝ) (z : ℂ)
    (hchart : ∀ i, q i z ≠ 0 → d z ∈ (e i).source)
    (hcut : ∀ i, φ i z ≠ 0 → q i z = 1) (hsum : ∑ i, φ i z = 1) :
    HasMFDerivAt IPlane JFour
      (fun w => masterFamily e q d (weightedNormalParameters d v e φ (z,w)) z) 0
      (frameColumn (fun j => v j z)).toContinuousLinearMap := by
  let N : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) := (frameColumn (fun j => v j z)).toContinuousLinearMap
  let B := weightedCoordinateParameters e (d z) (fun i => φ i z) N
  have hterm (i : Fin n) : (patchParameterVelocity e q d z i).comp B = (q i z * φ i z) • N := by
    apply ContinuousLinearMap.ext
    intro a
    by_cases h : q i z = 0
    · change (-q i z) • _ = (q i z * φ i z) • N a
      rw [h,neg_zero,zero_mul,zero_smul,zero_smul]
    · let D : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] Ambient :=
        (chartMDifferentiable (e i)).mfderiv (hchart i h)
      change (-q i z) • D.symm ((-φ i z) • D (N a)) = (q i z * φ i z) • N a
      rw [map_smul,D.symm_apply_apply,smul_smul]
      congr 1
      ring
  have hsumqφ : ∑ i, q i z * φ i z = 1 := by
    convert hsum using 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : φ i z = 0
    · rw [h,mul_zero]
    · rw [hcut i h,one_mul]
  have hsumjet : (((List.finRange n).map (patchParameterVelocity e q d z)).sum).comp B = N := by
    rw [← Fin.sum_univ_def]
    apply ContinuousLinearMap.ext
    intro a
    change (∑ i, patchParameterVelocity e q d z i) (B a) = N a
    simp only [ContinuousLinearMap.sum_apply]
    have ht (i : Fin n) : patchParameterVelocity e q d z i (B a) = (q i z * φ i z) • N a :=
      congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) => L a) (hterm i)
    simp_rw [ht]
    rw [← Finset.sum_smul,hsumqφ,one_smul]
  have hbase : HasMFDerivAt 𝓘(ℝ,Parameters n) JFour
      (fun p => orderedFamily e q d (List.finRange n) p z) (B 0)
      (((List.finRange n).map (patchParameterVelocity e q d z)).sum) := by
    rw [B.map_zero]
    exact ordered_family_parameter_first_jet e q d z hchart (List.finRange n)
  have hj := hbase.comp 0 B.hasMFDerivAt
  rw [hsumjet] at hj
  have heq : (fun w => masterFamily e q d (weightedNormalParameters d v e φ (z,w)) z) =
      (fun w => masterFamily e q d (B w) z) := by
    funext w
    rw [weighted_normal_parameters_eq_linear]
  rw [heq]
  exact hj

end Poincare4D.ActualImmersedNormalThickening
