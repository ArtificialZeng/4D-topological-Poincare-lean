import RetainedCornerPairLiteral
import NativeCornerVelocitiesCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology

namespace Poincare4D.ActualRetainedWhitneyCorners
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel MixedSpace NativeMixedSurjectiveOn)
open ActualOriginalMatchedWhitneyCircle (matchedCircleForPairProperty)

/-- Add both corner velocities to the very same physical arcs and circle. -/
theorem actual_retained_corners_from_mixed : retainedCornerFromMixedTarget := by
  intro X ι _ _ _ _ S g R E i j hS hg hi hj hOld
  obtain ⟨Γ, Δ, hΓ0, hΓ1, hΔ0, hΔ1, hΓinj, hΔinj, hΓsmooth, hΔsmooth, hΓreg, hΔreg,
    hAvoid, hInjA, hInjB, hCross, hA, hB, hVelA, hVelB,
    e, he, hFirst, hSecond, hRange, hParamA, hParamB, hSmoothA, hSmoothB, hRegA, hRegB,
    hNull⟩ := hOld
  have hΓcm : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,EuclideanSpace ℝ (Fin 3)) ∞
      (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) := hΓsmooth.contMDiff
  have hΓsm : ContMDiff 𝓘(ℝ,ℝ) SphereModel ∞ Γ := by
    simpa using ActualSmoothMorseNormalProducts.cellBoundary3_factor_smooth (fun t => (Γ t : EuclideanSpace ℝ (Fin 3)))
      hΓcm (fun t => (Γ t).property)
  have hΔsm : ContMDiff 𝓘(ℝ,ℝ) IPlane ∞ Δ := hΔsmooth.contMDiff
  have ht0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have ht1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := by simp
  have h0 : (S ∘ Γ) 0 = (g ∘ Δ) 0 := (hCross 0 ht0 0 ht0).mpr (Or.inl ⟨rfl,rfl⟩)
  have h1 : (S ∘ Γ) 1 = (g ∘ Δ) 1 := (hCross 1 ht1 1 ht1).mpr (Or.inr ⟨rfl,rfl⟩)
  have hMix0 : NativeMixedSurjectiveOn g S ({(Δ 0, Γ 0)} : Set MixedSpace) := by
    rwa [hΔ0, hΓ0]
  have hMix1 : NativeMixedSurjectiveOn g S ({(Δ 1, Γ 1)} : Set MixedSpace) := by
    rwa [hΔ1, hΓ1]
  exact ⟨Γ, Δ, hΓ0, hΓ1, hΔ0, hΔ1, hΓinj, hΔinj, hΓsmooth, hΔsmooth, hΓreg, hΔreg,
    hAvoid, hInjA, hInjB, hCross, hA, hB, hVelA, hVelB,
    e, he, hFirst, hSecond, hRange, hParamA, hParamB, hSmoothA, hSmoothB, hRegA, hRegB,
    hNull, h0, h1,
    actual_native_corner_velocities X S g Γ Δ 0 h0 hS hg hΓsm hΔsm hMix0 (hVelA 0 ht0) (hVelB 0 ht0),
    actual_native_corner_velocities X S g Γ Δ 1 h1 hS hg hΓsm hΔsm hMix1 (hVelA 1 ht1) (hVelB 1 ht1)⟩

theorem actual_retained_corners_forget : retainedCornerForgetTarget := by
  intro X ι _ _ _ _ S g R E i j h
  obtain ⟨Γ, Δ, hΓ0, hΓ1, hΔ0, hΔ1, hΓinj, hΔinj, hΓsmooth, hΔsmooth, hΓreg, hΔreg,
    hAvoid, hInjA, hInjB, hCross, hA, hB, hVelA, hVelB,
    e, he, hFirst, hSecond, hRange, hParamA, hParamB, hSmoothA, hSmoothB, hRegA, hRegB,
    hNull, _⟩ := h
  exact ⟨Γ, Δ, hΓ0, hΓ1, hΔ0, hΔ1, hΓinj, hΔinj, hΓsmooth, hΔsmooth, hΓreg, hΔreg,
    hAvoid, hInjA, hInjB, hCross, hA, hB, hVelA, hVelB,
    e, he, hFirst, hSecond, hRange, hParamA, hParamB, hSmoothA, hSmoothB, hRegA, hRegB, hNull⟩

end Poincare4D.ActualRetainedWhitneyCorners
#print axioms Poincare4D.ActualRetainedWhitneyCorners.actual_retained_corners_from_mixed
#print axioms Poincare4D.ActualRetainedWhitneyCorners.actual_retained_corners_forget
