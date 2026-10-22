import NativeExitTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualNativeExitData
open Set Filter Metric Topology
open Poincare4D.CoreReembedding
open Poincare4D.CoreReembedding.CleanDiskExitArc
open Poincare4D.ManifoldArcRealization.FiniteFamilyDiskClearing
open scoped ContDiff Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H' M : Type*} [TopologicalSpace H'] [TopologicalSpace M] [ChartedSpace H' M]
variable {J : ModelWithCorners ℝ E H'}
variable {H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
variable {I : ModelWithCorners ℝ ℂ H}

/-- The literal boundary germ forces its real-axis tangent into the actual
native disk tangent range. Only differentiability at the selected points is used. -/
theorem boundary_germ_first_vector_mem
    (F δ : ℂ → M) (hF : MDifferentiableAt 𝓘(ℝ, ℂ) J F 0)
    (q : ℂ) (hδ : MDifferentiableAt 𝓘(ℝ, ℂ) J δ q)
    (hshared : (fun u : ℝ => F (u : ℂ)) =ᶠ[𝓝 0]
      (fun u : ℝ => δ (boundaryCurve q u))) :
    mfderiv 𝓘(ℝ, ℂ) J F 0 (1 : ℂ) ∈ (mfderiv 𝓘(ℝ, ℂ) J δ q).range := by
  have hleft := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) (I'' := J)
    (0 : ℝ) (by simpa using hF) ((show ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ Complex.ofRealCLM from Complex.ofRealCLM.contDiff.contMDiff).mdifferentiable (by simp) 0)
  have hright := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) (I'' := J)
    (0 : ℝ) (by simpa using hδ) ((contDiff_boundaryCurve q).contMDiff.mdifferentiable (by simp) 0)
  have heq := hshared.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := J)
  have hbase : δ (boundaryCurve q 0) = F ((0 : ℝ) : ℂ) := hshared.self_of_nhds.symm
  have hcast (v : E) : tangentSpaceCast J (δ (boundaryCurve q 0)) (F ((0 : ℝ) : ℂ)) v = v := by
    rw [hbase]
    rfl
  have hh := congrArg (fun L => L (1 : ℝ)) heq
  change mfderiv 𝓘(ℝ, ℝ) J (F ∘ Complex.ofRealCLM) 0 (1 : ℝ) =
    tangentSpaceCast J (δ (boundaryCurve q 0)) (F ((0 : ℝ) : ℂ))
      (mfderiv 𝓘(ℝ, ℝ) J (δ ∘ boundaryCurve q) 0 (1 : ℝ)) at hh
  rw [hcast, hleft, hright] at hh
  change mfderiv 𝓘(ℝ, ℂ) J F 0
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) Complex.ofRealCLM 0 (1 : ℝ)) =
    mfderiv 𝓘(ℝ, ℂ) J δ (boundaryCurve q 0)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (boundaryCurve q) 0 (1 : ℝ)) at hh
  rw [boundaryCurve_zero] at hh
  have hi : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun u : ℝ => (u : ℂ)) 0 (1 : ℝ) = (1 : ℂ) := by
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) Complex.ofRealCLM 0 (1 : ℝ) = (1 : ℂ)
    rw [ContinuousLinearMap.mfderiv_eq]
    rfl
  change mfderiv 𝓘(ℝ, ℂ) J F 0
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun u : ℝ => (u : ℂ)) 0 (1 : ℝ)) = _ at hh
  rw [hi] at hh
  exact ⟨mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (boundaryCurve q) 0 (1 : ℝ), hh.symm⟩

/-- The second coordinate vector is transverse because the chart has two
real dimensions and the first vector is fixed by the boundary germ. -/
theorem boundary_germ_transverse
    (F δ : ℂ → M) (hF : MDifferentiableAt 𝓘(ℝ, ℂ) J F 0)
    (q : ℂ) (hδ : MDifferentiableAt 𝓘(ℝ, ℂ) J δ q)
    (hshared : (fun u : ℝ => F (u : ℂ)) =ᶠ[𝓝 0]
      (fun u : ℝ => δ (boundaryCurve q u)))
    (hnon : ¬ (mfderiv 𝓘(ℝ, ℂ) J F 0).range ≤ (mfderiv 𝓘(ℝ, ℂ) J δ q).range) :
    mfderiv 𝓘(ℝ, ℂ) J F 0 Complex.I ∉ (mfderiv 𝓘(ℝ, ℂ) J δ q).range := by
  intro hI
  have h1 := boundary_germ_first_vector_mem F δ hF q hδ hshared
  apply hnon
  rintro v ⟨z, rfl⟩
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  rw [hz, map_add, map_smul, map_smul]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ hI)

end Poincare4D.ActualNativeExitData
