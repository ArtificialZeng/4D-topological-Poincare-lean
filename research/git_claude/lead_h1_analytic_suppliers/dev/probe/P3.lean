import HTCollar
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
theorem ha_Icc_mfderiv_injective (t : unitInterval) (u : TangentSpace (𝓡∂ 1) t)
    (h : mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t u = 0) : u = 0 := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by simp
  obtain ⟨X, hone⟩ : ∃ X : TangentSpace (𝓡∂ 1) t,
      mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t X = (1 : ℝ) :=
    ⟨_, mfderiv_subtypeVal_Icc_one (x := (0 : ℝ)) (y := 1) t⟩
  have hne : X ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hone
    exact zero_ne_one hone
  obtain ⟨c, hc⟩ :=
    (finrank_eq_one_iff_of_nonzero' (V := EuclideanSpace ℝ (Fin 1)) X hne).mp hfin u
  have h' : c • mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : unitInterval → ℝ) t X = 0 := by
    rw [← map_smul]; rw [hc]; exact h
  rw [hone] at h'
  have hc0 : c = 0 := by simpa [smul_eq_mul] using h'
  rw [← hc, hc0, zero_smul]
end Poincare4D.H1.Handle
