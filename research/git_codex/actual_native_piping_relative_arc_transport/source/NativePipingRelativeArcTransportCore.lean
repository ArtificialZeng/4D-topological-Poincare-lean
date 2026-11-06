import NativePipingRelativeArcTransportTarget
import NativeWhitneyPipingTransitionBlocksCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualNativePipingRelativeArcTransport
open WholeWhitneyCollar (upper)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualNativeWhitneyPipingSourceArc (pipingUpperHeight)
open ActualNativeWhitneyPipingCellAvoidance (pipingArcAvoidanceRead)
open DifferentialGeometry.Topology (CellBoundary)

theorem nativePipingRelativeArcTransportTarget_holds : nativePipingRelativeArcTransportTarget := by
  intro X ι _ _ _ _ S g R E i j D β β₁ p y t₀ Obstacles γ H hRead hβ₁ hOn hArc hFibre hGerm
  rcases hRead with ⟨h₀,h₁,hInj,hγ,hDer,hInt,hFormula,hPos,hSmooth,hImm,hEmb,hUniq,
    hHit₀,hHit₁,hCap,hImage,hAvoid⟩
  let cap := g '' closedBall (0 : ℂ) R
  have hCapRead (z : ℂ) : β₁ z ∈ cap ↔ β z ∈ cap := by
    constructor
    · rintro ⟨x,hx,he⟩
      exact ⟨x,hx,((hFibre z (g x) ⟨x,hx,rfl⟩).mp he.symm).symm⟩
    · rintro ⟨x,hx,he⟩
      exact ⟨x,hx,((hFibre z (g x) ⟨x,hx,rfl⟩).mpr he.symm).symm⟩
  have hZeroCap : β (γ 0) ∈ cap := (hCap 0 (by simp)).mpr (Or.inl rfl)
  have hOneCap : β (γ 1) ∈ cap := (hCap 1 (by simp)).mpr (Or.inr rfl)
  have hNewSmooth : ContMDiff 𝓘(ℝ,ℝ) JFour ∞ (β₁ ∘ γ) :=
    hβ₁.comp hγ.contMDiff
  have hNewImm : ∀ t ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ,ℝ) JFour (β₁ ∘ γ) t (1 : ℝ) ≠ 0 := by
    intro t ht
    by_cases hEnd : t = 1
    · subst t
      have hEq : β₁ ∘ γ =ᶠ[𝓝 (1 : ℝ)] β ∘ γ :=
        (hGerm (γ 1) hOneCap).comp_tendsto hγ.continuous.continuousAt.tendsto
      rw [hEq.mfderiv_eq]
      exact hImm 1 (by simp)
    · have htIco : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1,lt_of_le_of_ne ht.2 hEnd⟩
      have hNear : ∀ᶠ s in 𝓝 t, γ s ∈ interior complexLens :=
        hγ.continuous.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hInt t htIco))
      have hEq : β₁ ∘ γ =ᶠ[𝓝 t] H ∘ (β ∘ γ) := by
        filter_upwards [hNear] with s hs
        exact hOn (γ s) (interior_subset hs)
      have hH : MDifferentiableAt JFour JFour H (β (γ t)) :=
        H.contMDiff.mdifferentiableAt (by simp)
      have hOld : MDifferentiableAt 𝓘(ℝ,ℝ) JFour (β ∘ γ) t :=
        hSmooth.mdifferentiableAt (by simp)
      have hInv : Injective (mfderiv JFour JFour H (β (γ t))) :=
        (DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
          H.toPartialDiffeomorph (by simp) (mem_univ _)).bijective.injective
      rw [hEq.mfderiv_eq,mfderiv_comp t hH hOld]
      change mfderiv JFour JFour H (β (γ t)) (mfderiv 𝓘(ℝ,ℝ) JFour (β ∘ γ) t 1) ≠ 0
      intro he
      exact hImm t ht (hInv (he.trans (map_zero _).symm))
  have hNewEmb : IsClosedEmbedding (fun t : Icc (0 : ℝ) 1 => β₁ (γ t.val)) := by
    have hFn : (fun t : Icc (0 : ℝ) 1 => β₁ (γ t.val)) =
        H ∘ (fun t : Icc (0 : ℝ) 1 => β (γ t.val)) := by
      funext t
      exact hArc t.val t.property
    rw [hFn]
    exact H.toHomeomorph.isClosedEmbedding.comp hEmb
  have hNewUniq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ complexLens,
      β₁ z = β₁ (γ t) → z = γ t := by
    intro t ht z hz he
    apply hUniq t ht z hz
    apply H.injective
    exact (hOn z hz).symm.trans (he.trans (hArc t ht))
  have hNewImage : (β₁ ∘ γ) '' Icc (0 : ℝ) 1 ∩ cap = {g y,g (D.Δ t₀)} := by
    rw [← hImage]
    ext x
    constructor
    · rintro ⟨⟨t,ht,he⟩,hx⟩
      exact ⟨⟨t,ht,(hFibre (γ t) x hx).mp he⟩,hx⟩
    · rintro ⟨⟨t,ht,he⟩,hx⟩
      exact ⟨⟨t,ht,(hFibre (γ t) x hx).mpr he⟩,hx⟩
  exact ⟨h₀,h₁,hInj,hγ,hDer,hInt,hFormula,hPos,hNewSmooth,hNewImm,hNewEmb,hNewUniq,
    (hGerm (γ 0) hZeroCap).eq_of_nhds.trans hHit₀,
    (hGerm (γ 1) hOneCap).eq_of_nhds.trans hHit₁,
    fun t ht => (hCapRead (γ t)).trans (hCap t ht),hNewImage,hAvoid⟩

end Poincare4D.ActualNativePipingRelativeArcTransport

#print axioms Poincare4D.ActualNativePipingRelativeArcTransport.nativePipingRelativeArcTransportTarget_holds
