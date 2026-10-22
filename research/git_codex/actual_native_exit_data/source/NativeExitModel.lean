import NativeExitMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualNativeExitData
open Set Filter Topology Function
open ActualNativeStartData ActualSmoothMorseNormalProducts
open ManifoldArcRealization.FiniteFamilyDiskClearing
open CoreReembedding.CleanDiskExitArc
open scoped ContDiff Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable {J : ModelWithCorners ℝ E H}
variable {N : Type*} [TopologicalSpace N] [ChartedSpace E2 N] [IsManifold 𝓘(ℝ,E2) ∞ N]

/-- The same source surface, changing only its E2 model coordinates to complex
coordinates accepted by the existing ExitData structure. -/
theorem exists_exit_data_native
    (f : N → M) (hf : ContMDiff 𝓘(ℝ,E2) J ∞ f)
    (hreg : ∀ y, Injective (mfderiv 𝓘(ℝ,E2) J f y))
    (δ : ℂ → M) (q : ℂ) (hδ : MDifferentiableAt 𝓘(ℝ,ℂ) J δ q)
    (γ : ℝ → N) (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ)
    (hγreg : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ 0))
    (hboundary : (fun u => f (γ u)) =ᶠ[𝓝 0] (fun u => δ (boundaryCurve q u)))
    (hunique : ∀ y, f y = δ q → y = γ 0)
    (htrans : ¬ (mfderiv 𝓘(ℝ,E2) J f (γ 0)).range ≤ (mfderiv 𝓘(ℝ,ℂ) J δ q).range)
    (U : Set N) (hU : IsOpen U) (hγU : γ 0 ∈ U) :
    ∃ d : ExitData (I := sphereComplexModel) (J := J) f δ q,
      d.chart.source ⊆ U ∧ d.chart.symm 0 = γ 0 ∧
      Injective (mfderiv 𝓘(ℝ,ℂ) J d.param 0) := by
  have himm : ∀ y, IsDiffImmersionAt sphereComplexModel J f y := by
    intro y
    exact ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
      (injective_mfderiv_complex_model hf y (hreg y))
  have hγimm : IsDiffImmersionAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ 0 :=
    ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hγreg
  have hγcomplex : ContMDiff 𝓘(ℝ,ℝ) sphereComplexModel ∞ γ :=
    (sphereModelChange (N:=N)).contMDiff.comp hγ
  have hγcomplexImm : IsDiffImmersionAt 𝓘(ℝ,ℝ) sphereComplexModel γ 0 :=
    hγimm.comp_isLocalDiffeomorphAt_right ((sphereModelChange (N:=N)).isLocalDiffeomorph _) (by simp)
  have ht : ¬ (mfderiv sphereComplexModel J f (γ 0)).range ≤ (mfderiv 𝓘(ℝ,ℂ) J δ q).range := by
    rw [range_mfderiv_complex_model hf]
    exact htrans
  exact exists_exit_data_of_interior f (smooth_complex_model hf) himm δ q hδ γ
    hγcomplex hγcomplexImm BoundarylessManifold.isInteriorPoint hboundary hunique ht U hU hγU

end Poincare4D.ActualNativeExitData
