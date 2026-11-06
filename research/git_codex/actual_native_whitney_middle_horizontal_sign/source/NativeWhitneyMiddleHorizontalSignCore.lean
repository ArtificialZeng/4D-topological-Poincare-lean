import NativeWhitneyMiddleHorizontalSignLiteral

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyMiddleHorizontalSign
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)

theorem nativeWhitneyMiddleHorizontalSignTarget_holds :
    nativeWhitneyMiddleHorizontalSignTarget := by
  intro X _ _ _ _ Φ W U sheet ρ l u d γ A hd hChart hRank D det
  obtain ⟨_,_,_,_,_,hγ,_,_,hData⟩ := hChart
  let Ω : Set ℂ := d ⁻¹' Φ.target
  let read : ℂ → ℂ × ℂ := Φ.symm ∘ d
  let F : ℂ → ℂ := Prod.fst ∘ read
  have hΩ : IsOpen Ω := Φ.open_target.preimage hd.continuous
  have hΓΩ : MapsTo γ (Ioo l u) Ω := by
    intro t ht
    obtain ⟨_,_,_,_,hOverlap⟩ := hData t ht
    exact hOverlap.2.2.2.2.1
  have hRead : ContMDiffOn IPlane TubeModel ∞ read Ω :=
    Φ.symm.contMDiffOn.comp hd.contMDiffOn (fun _ hz => hz)
  have hProj : ContMDiff TubeModel IPlane ∞ (Prod.fst : ℂ × ℂ → ℂ) := contMDiff_fst
  have hSmooth : ContDiffOn ℝ ∞ F Ω := (hProj.comp_contMDiffOn hRead).contDiffOn
  have hDerivative (t : ℝ) (ht : t ∈ Ioo l u) :
      D t = fderiv ℝ F (γ t) := by
    let z := γ t
    have hΦD : MDifferentiableAt JFour TubeModel Φ.symm (d z) :=
      Φ.symm.mdifferentiableAt (by simp) (hΓΩ ht)
    have hdD : MDifferentiableAt IPlane JFour d z := hd.mdifferentiableAt (by simp)
    have hReadD : MDifferentiableAt IPlane TubeModel read z := hΦD.comp z hdD
    have hMf : mfderiv IPlane IPlane F z =
        (mfderiv TubeModel IPlane (Prod.fst : ℂ × ℂ → ℂ) (read z)).comp
          (mfderiv IPlane TubeModel read z) :=
      mfderiv_comp z (mdifferentiableAt_fst (I := IPlane) (I' := IPlane)) hReadD
    have hFst : mfderiv TubeModel IPlane (Prod.fst : ℂ × ℂ → ℂ) (read z) =
        ContinuousLinearMap.fst ℝ ℂ ℂ := mfderiv_fst
    have hOrdinary : mfderiv IPlane IPlane F z = fderiv ℝ F z := mfderiv_eq_fderiv
    rw [hOrdinary, hFst,
      show mfderiv IPlane TubeModel read z = _ from mfderiv_comp z hΦD hdD] at hMf
    exact hMf.symm
  have hDcont : ContinuousOn D (Ioo l u) :=
    (((hSmooth.continuousOn_fderiv_of_isOpen hΩ (by simp)).comp
      hγ.continuousOn hΓΩ)).congr hDerivative
  have hDetCont : ContinuousOn det (Ioo l u) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn hDcont
  have hPoint (t : ℝ) (ht : t ∈ Ioo l u) :
      Bijective (D t) ∧ det t ≠ 0 := by
    let z := γ t
    obtain ⟨_,_,_,_,hOverlap⟩ := hData t ht
    have htgt : d z ∈ Φ.target := hOverlap.2.2.2.2.1
    obtain ⟨L,hL⟩ := DifferentialGeometry.VectorField.isInvertible_mfderiv_partialDiffeomorph
      Φ.symm (by simp) htgt
    have hN (v : ℂ) :
        (mfderiv JFour TubeModel Φ.symm (d z) (mfderiv IPlane JFour d z v)).2 = 0 :=
      (hOverlap.2.2.2.2.2 _).mpr ⟨v,rfl⟩
    have hInj : Injective (D t) := by
      intro v w hvw
      apply hRank t ht
      apply L.injective
      have hFirst :
          (mfderiv JFour TubeModel Φ.symm (d z) (mfderiv IPlane JFour d z v)).1 =
          (mfderiv JFour TubeModel Φ.symm (d z) (mfderiv IPlane JFour d z w)).1 := hvw
      have hBoth := Prod.ext hFirst ((hN v).trans (hN w).symm)
      exact (DFunLike.congr_fun hL _).trans (hBoth.trans (DFunLike.congr_fun hL _).symm)
    let E := LinearEquiv.ofInjectiveEndo (D t).toLinearMap hInj
    have hNZ : det t ≠ 0 := by
      change LinearMap.det E.toLinearMap ≠ 0
      rw [← LinearEquiv.coe_det]
      exact Units.ne_zero (LinearEquiv.det E)
    exact ⟨⟨hInj,E.surjective⟩,hNZ⟩
  refine ⟨hDcont,fun t ht => ⟨hDerivative t ht,hPoint t ht⟩,?_⟩
  intro s hs t ht
  rcases (hPoint s hs).2.lt_or_gt with hn | hp
  · have ht' : det t < 0 := by
      by_contra! h
      obtain ⟨x,hx,hzero⟩ := isPreconnected_Ioo.intermediate_value hs ht hDetCont ⟨hn.le,h⟩
      exact (hPoint x hx).2 hzero
    exact ⟨by rw [sign_neg hn,sign_neg ht'],mul_pos_of_neg_of_neg hn ht'⟩
  · have ht' : 0 < det t := by
      by_contra! h
      obtain ⟨x,hx,hzero⟩ := isPreconnected_Ioo.intermediate_value ht hs hDetCont ⟨h,hp.le⟩
      exact (hPoint x hx).2 hzero
    exact ⟨by rw [sign_pos hp,sign_pos ht'],mul_pos hp ht'⟩

end Poincare4D.ActualNativeWhitneyMiddleHorizontalSign
#print axioms Poincare4D.ActualNativeWhitneyMiddleHorizontalSign.nativeWhitneyMiddleHorizontalSignTarget_holds
