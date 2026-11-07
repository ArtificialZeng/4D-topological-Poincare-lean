import AccumulatedCapExitLiteral
import NativePipingExitSourceGermCore
import NativeWhitneyPipingEndpointNormalCore
import NativePairDerivativeAlgebra
import LensBoundaryFacts

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativePipingAccumulatedCapExit
open ManifoldRelativeImmersion (IPlane JFour)
open WholeWhitneyCollar (lens upper lensUpper)
open CollarFillingInsertion (lens_frontier_iff)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualImmersionSelfPairs (tangentTransport)
open ActualLocalPairTransversality (tangentTransport_apply_native)
open ActualNativeWhitneyPipingSourceArc (pipingUpperHeight)
open ActualNativeWhitneyPipingEndpointNormal (nativeWhitneyPipingEndpointNormalTarget_holds)
open ActualNativePipingExitSourceGerm (nativePipingExitSourceGermTarget_holds)

/-- The original upper exit lies outside the actual moving support. Restrict the
same exit chart there and transfer its full source reads to the current cap. -/
theorem nativePipingAccumulatedCapExitTarget_holds : nativePipingAccumulatedCapExitTarget := by
  intro X ι _ _ _ _ S g R E i j D C β f O Pacc
    hSupport hOff hSmooth hCompact hFrontierRoom hFixed γ y₀ t₀ h₀
    ht₀ hγ₁ hγ hReg hOut hRank hCompl c σ hc hσ hσReal hσEdge U hU hEU
    yₑ ψ βs f₁ v₁
  obtain ⟨hgExit,hNormal,hNormalNe,hOldNot,_⟩ :=
    nativeWhitneyPipingEndpointNormalTarget_holds X ι S g R E i j D C β O
      hSupport hOff hSmooth γ y₀ t₀ h₀ ht₀ hγ₁ hγ hReg hOut hRank hCompl
  have hTime : t₀ ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨hl,hu⟩ := ht₀
    unfold originalJetLower at hl
    unfold originalJetUpper at hu
    exact ⟨by linarith [D.etaPos],by linarith [D.etaPos]⟩
  let t : unitInterval := ⟨t₀,hTime.1.le,hTime.2.le⟩
  have hUpperFront : upper t₀ ∈ frontier lens :=
    (lens_frontier_iff (lensUpper t)).mpr (Or.inr rfl)
  have hFront : γ 1 ∈ frontier complexLens := by
    have hEq : planeCoordinates ⁻¹' frontier lens = frontier complexLens :=
      planeCoordinates.toHomeomorph.preimage_frontier lens
    rw [← hEq]
    change planeCoordinates (γ 1) ∈ frontier lens
    rw [hγ₁,planeCoordinates.apply_symm_apply]
    exact hUpperFront
  have hOutside : yₑ ∉ Pacc := by
    intro hP
    have hSafe : β (γ 1) ∉ g '' Pacc ∪ f '' Pacc :=
      hFrontierRoom ⟨γ 1,hFront,rfl⟩
    exact hSafe (Or.inl ⟨yₑ,hP,hgExit⟩)
  have hFG : f =ᶠ[𝓝 yₑ] g := by
    filter_upwards [hCompact.isClosed.isOpen_compl.mem_nhds hOutside] with x hx
    exact hFixed hx
  have hExit : f yₑ = β (γ 1) := hFG.eq_of_nhds.trans hgExit
  have hDerivative :
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour f yₑ) =
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour g yₑ) :=
    (hFG.mfderiv_eq (I := IPlane) (I' := JFour)).trans (by rfl)
  have hTransport (k : ℂ → X) {z : X} (h : k yₑ = z) :
      (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour k yₑ)).toLinearMap :
        ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = (mfderiv IPlane JFour k yₑ).toLinearMap := by
    apply LinearMap.ext
    intro u
    exact tangentTransport_apply_native h (mfderiv IPlane JFour k yₑ u)
  have hCurrentNot : v₁ ∉ (((tangentTransport hExit).toContinuousLinearMap.comp
      (mfderiv IPlane JFour f yₑ)).range) := by
    change v₁ ∉ (((tangentTransport hgExit).toContinuousLinearMap.comp
      (mfderiv IPlane JFour g yₑ)).toLinearMap.range) at hOldNot
    rw [hTransport f hExit,congrArg ContinuousLinearMap.toLinearMap hDerivative]
    rw [hTransport g hgExit] at hOldNot
    exact hOldNot
  obtain ⟨Ψ,hSource,hZero,hInvZero,hTarget,hRead,hOldSmooth,hOldInv,hOldCenter,
      hOldEdge,hOldImag⟩ :=
    nativePipingExitSourceGermTarget_holds X ι S g R E i j D C β O
      hSupport hOff hSmooth γ t₀ c σ ht₀ hγ₁ hc hσ hσReal hσEdge hNormalNe
      (U ∩ Paccᶜ) (hU.inter hCompact.isClosed.isOpen_compl) ⟨hEU,hOutside⟩
  have hEqOn : EqOn (f ∘ ψ) (g ∘ ψ) Ψ.source := by
    intro z hz
    have hOutP : Ψ z ∉ Pacc := (hTarget (Ψ.map_source hz)).2.2
    have hψRead : Ψ z = ψ z := hRead hz
    have hOutψ : ψ z ∉ Pacc := by
      rw [← hψRead]
      exact hOutP
    exact hFixed hOutψ
  have hGerm : f₁ =ᶠ[𝓝 0] (g ∘ ψ) := by
    filter_upwards [Ψ.open_source.mem_nhds hSource] with z hz
    exact hEqOn hz
  have hJet : mfderiv IPlane JFour f₁ 0 = mfderiv IPlane JFour (g ∘ ψ) 0 :=
    (hGerm.mfderiv_eq (I := IPlane) (I' := JFour)).trans (by rfl)
  have hCurrentSmooth : ContMDiffOn IPlane JFour ∞ f₁ Ψ.source :=
    hOldSmooth.congr hEqOn
  have hCurrentInv : ∀ x ∈ Ψ.target, f₁ (Ψ.symm x) = f x := by
    intro x hx
    exact (hEqOn (Ψ.map_target hx)).trans
      ((hOldInv x hx).trans (hFixed (hTarget hx).2.2).symm)
  have hCenter : f₁ 0 = βs 1 := (hEqOn hSource).trans hOldCenter
  have hReal : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝 0) (𝓝 (0 : ℂ)) := by
    simpa using Complex.continuous_ofReal.continuousAt.tendsto (x := (0 : ℝ))
  have hEdge : ∀ᶠ u : ℝ in 𝓝 0, f₁ (u : ℂ) = βs (1+(u:ℂ)*Complex.I) := by
    filter_upwards [hGerm.comp_tendsto hReal,hOldEdge] with u hu hv
    exact hu.trans hv
  have hImag : mfderiv IPlane JFour f₁ 0 Complex.I ∉
      LinearMap.range (mfderiv IPlane JFour βs 1).toLinearMap := by
    rw [hJet]
    exact hOldImag
  exact ⟨hExit,hNormal,hNormalNe,hCurrentNot,Ψ,hSource,hZero,hInvZero,hTarget,hRead,
    hEqOn,hCurrentSmooth,hCurrentInv,hCenter,hGerm,hJet,hEdge,hImag⟩

end Poincare4D.ActualNativePipingAccumulatedCapExit

#print axioms Poincare4D.ActualNativePipingAccumulatedCapExit.nativePipingAccumulatedCapExitTarget_holds
