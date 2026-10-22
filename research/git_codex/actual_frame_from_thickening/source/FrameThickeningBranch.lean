import FrameThickeningMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFrameFromThickening
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualGlobalPlumbingCompatibility ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening

/-- B differentiates the actual open room equality, preserving C, δ and ρ. -/
theorem actualPrescribedBranchJetTarget_holds : actualPrescribedBranchJetTarget := by
  intro X _ _ _ _ d S E x δ ρ hδ hρ hρE hx localMap C heq
  let T : (ℂ × ℂ) → (ℂ × ℂ) := fun p => (x+p.1,p.2)
  let D : Set (ℂ × ℂ) := ball (0 : ℂ) δ ×ˢ ball (0 : ℂ) ρ
  have hD : IsOpen D := isOpen_ball.prod isOpen_ball
  have h0 : (0,0) ∈ D := ⟨mem_ball_self hδ,mem_ball_self hρ⟩
  have hT : ContMDiff ICoord (IPlane.prod IPlane) ∞ T :=
    (contDiff_const.add contDiff_fst).contMDiff.prodMk contDiff_snd.contMDiff
  have hmaps : MapsTo T D (E.Omega ×ˢ ball (0 : ℂ) E.rho) := by
    intro p hp
    exact ⟨hx ⟨p.1,hp.1,rfl⟩,lt_of_lt_of_le hp.2 hρE⟩
  have hsm : ContMDiffOn ICoord JFour ∞ (E.H ∘ T) D :=
    E.smooth.comp hT.contMDiffOn hmaps
  have hlocal : ContMDiffOn ICoord JFour ∞ (localMap ∘ C.Lambda) D := by
    apply hsm.congr
    intro p hp
    exact (heq p.1 hp.1 p.2 hp.2).symm
  have hc : localMap (C.Lambda (0,0)) = E.H (x,0) := by
    simpa only [add_zero] using (heq 0 h0.1 0 h0.2).symm
  have hj : mfderiv ICoord JFour (localMap ∘ C.Lambda) (0,0) =
      (tangentSpaceCast JFour (E.H (x,0)) (localMap (C.Lambda (0,0))) :
        TangentSpace JFour (E.H (x,0)) →L[ℝ] TangentSpace JFour (localMap (C.Lambda (0,0)))) ∘L
      mfderiv (IPlane.prod IPlane) JFour E.H (x,0) := by
    have hfirst : HasMFDerivAt ICoord IPlane (fun p : ℂ × ℂ => x+p.1) (0,0)
        (ContinuousLinearMap.fst ℝ ℂ ℂ) :=
      (hasFDerivAt_fst.const_add x).hasMFDerivAt
    have hsecond : HasMFDerivAt ICoord IPlane (fun p : ℂ × ℂ => p.2) (0,0)
        (ContinuousLinearMap.snd ℝ ℂ ℂ) :=
      hasFDerivAt_snd.hasMFDerivAt
    have hTd : HasMFDerivAt ICoord (IPlane.prod IPlane) T (0,0)
        (ContinuousLinearMap.id ℝ (ℂ × ℂ)) := by
      convert! hfirst.prodMk hsecond using 1
    have hEH : MDifferentiableAt (IPlane.prod IPlane) JFour E.H (T (0,0)) :=
      (E.smooth.contMDiffAt ((E.open_Omega.prod isOpen_ball).mem_nhds (hmaps h0))).mdifferentiableAt
        (by simp)
    have hchain := (hEH.hasMFDerivAt.comp (0,0) hTd).mfderiv
    have hevent : (localMap ∘ C.Lambda) =ᶠ[𝓝 (0,0)] (E.H ∘ T) :=
      Filter.eventuallyEq_of_mem (hD.mem_nhds h0)
        (fun p hp => (heq p.1 hp.1 p.2 hp.2).symm)
    have hdiff := hevent.mfderiv_eq (I := ICoord) (I' := JFour)
    have hpoint := mfderiv_congr_point (I := IPlane.prod IPlane) (I' := JFour)
      (f := E.H) (show T (0,0) = (x,0) by simp [T])
    apply ContinuousLinearMap.ext
    intro p
    have ha := congrArg (fun A : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) => A p) hdiff
    have hb := congrArg (fun A : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) => A p) hchain
    have hp := congrArg (fun A : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) => A p) hpoint
    exact ha.trans (hb.trans hp)
  refine ⟨{
    «change» := C
    source_radius := δ
    normal_radius := ρ
    source_radius_pos := hδ
    normal_radius_pos := hρ
    local_smooth := hlocal
    original_axis := ?_
    center_eq := hc
    native_full_jet := hj },rfl,rfl,rfl⟩
  intro u hu
  exact (heq u hu 0 (mem_ball_self hρ)).symm.trans
    (E.zero (x+u) (hx ⟨u,hu,rfl⟩))

end Poincare4D.ActualFrameFromThickening
