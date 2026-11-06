import NativePipingStripDifferentialInputsTarget
import NativePairDerivativeAlgebra
import DifferentialGeometry.Topology.VectorField.PartialDiffeomorphLinearization

noncomputable section
set_option autoImplicit false
open Set Function Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualNativePipingStripDifferentialInputs
open ManifoldRelativeImmersion (IPlane JFour)
open ActualImmersionSelfPairs (tangentTransport)

theorem nativePipingStripDifferentialInputsTarget_holds :
    nativePipingStripDifferentialInputsTarget := by
  intro X _ _ _ _ β g σ p y hβ hg hσ hsource haxis hrank hσ0 h hgrank hcompl
  dsimp
  let shift : ℂ → ℂ := fun z => y + z
  change _ ∧ ContMDiff IPlane JFour ∞ (g ∘ shift) ∧ _ ∧
    g (shift 0) = β (σ 0) ∧ _ ∧
    Disjoint _ (LinearMap.range (mfderiv IPlane JFour (g ∘ shift) 0).toLinearMap)
  have hσSmooth : ContMDiff IPlane IPlane ∞ (σ : ℂ → ℂ) := hσ.contMDiff
  have hshiftSmooth : ContMDiff IPlane IPlane ∞ shift :=
    (contDiff_const.add contDiff_id).contMDiff
  have hβChain (z : ℂ) :
      mfderiv IPlane JFour (β ∘ (σ : ℂ → ℂ)) z =
        (mfderiv IPlane JFour β (σ z)).comp (mfderiv IPlane IPlane (σ : ℂ → ℂ) z) :=
    mfderiv_comp z (hβ.mdifferentiableAt (by simp)) (hσSmooth.mdifferentiableAt (by simp))
  have haxisRank : ∀ t ∈ Icc (0 : ℝ) 1,
      Injective (mfderiv IPlane JFour (β ∘ (σ : ℂ → ℂ)) (t : ℂ)) := by
    intro t ht
    have hσsource := hsource (mem_image_of_mem Complex.ofReal ht)
    obtain ⟨D, hD⟩ :=
      DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph σ (by simp) hσsource
    rw [hβChain, ← hD]
    exact (hrank _ (haxis t ht)).comp D.injective
  have hshift0 : shift 0 = y := add_zero y
  have hshiftDerivative : mfderiv IPlane IPlane shift 0 = ContinuousLinearMap.id ℝ ℂ := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).const_add y).fderiv
  have hf₀Derivative : mfderiv IPlane JFour (g ∘ shift) 0 = mfderiv IPlane JFour g y := by
    rw [mfderiv_comp 0 (hg.mdifferentiableAt (by simp)) (hshiftSmooth.mdifferentiableAt (by simp)),
      hshiftDerivative, hshift0]
    ext z
    rfl
  have hβRange :
      (mfderiv IPlane JFour (β ∘ (σ : ℂ → ℂ)) 0).range ≤ (mfderiv IPlane JFour β p).range := by
    rw [hβChain, hσ0]
    rintro _ ⟨z, rfl⟩
    exact ⟨mfderiv IPlane IPlane (σ : ℂ → ℂ) 0 z, rfl⟩
  have htransport :
      (tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g y) =
        mfderiv IPlane JFour g y := by
    ext z
    exact ActualLocalPairTransversality.tangentTransport_apply_native h (mfderiv IPlane JFour g y z)
  rw [htransport] at hcompl
  refine ⟨hβ.comp hσSmooth, hg.comp hshiftSmooth, haxisRank, ?_, ?_, ?_⟩
  · rw [hshift0, hσ0]
    exact h
  · change Injective (mfderiv IPlane JFour (g ∘ shift) 0)
    rwa [hf₀Derivative]
  · rw [hf₀Derivative]
    exact hcompl.disjoint.mono_left hβRange

end Poincare4D.ActualNativePipingStripDifferentialInputs

#print axioms Poincare4D.ActualNativePipingStripDifferentialInputs.nativePipingStripDifferentialInputsTarget_holds
