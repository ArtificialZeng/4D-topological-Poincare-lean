import NativeWhitneyLowerSignTransportLiteral

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyLowerSignTransport
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeStartData (sphereComplexCoordinates)
open ActualNativeWhitneyCornerTubeInwardJet (CornerModel TubeModel)
open ActualNativeWhitneyLensSeamCoordinates (seamTime)
open ActualNativeWhitneyMiddleHorizontalSign (middleHorizontalDerivative)

theorem nativeWhitneyLowerSignTransportTarget_holds :
    nativeWhitneyLowerSignTransportTarget := by
  intro X ι _ _ _ _ S g R E i Γ Δ rev G e Φ W U ρ l u t hS heSrc hΓ hDomain ht
    hAxes hChart s hs p q x κ B Q D T
  obtain ⟨_,hCsrc,_,hCread,_,_,_,_,_,_,_,hκSrc,hκRead,_,K,hK,hColumn⟩ :=
    hAxes t (Ioo_subset_Icc_self (hDomain ht)) hs
  have hp : p = S q := by
    have h := (G.edges s hs).1
    change p = S (Γ (seamTime rev s)) at h
    have hTime : seamTime rev s = t := by cases rev <;> simp [s,seamTime]
    rw [hTime] at h
    exact h
  have hpC : p ∈ G.chart.source := hp.symm ▸ hCsrc
  obtain ⟨hρ,_,hSource,_,_,_,_,_,hData⟩ := hChart
  obtain ⟨heW,hΦAt,_,hAt,hOverlap⟩ := hData t ht
  have hpΦ : p = Φ (e q,0) := hp.trans hΦAt.symm
  have hΦS : (e q,0) ∈ Φ.source := by
    rw [hSource]
    exact ⟨heW,mem_ball_self hρ⟩
  have hpT : p ∈ Φ.target := hpΦ.symm ▸ Φ.map_source hΦS
  have heq : q ∈ e.source := by
    rw [heSrc]
    simp only [mem_compl_iff,mem_singleton_iff]
    exact fun h => (ne_of_gt (hDomain ht).1) (hΓ h)
  have heT : e q ∈ e.target := e.map_source heq
  let M := mfderiv SphereModel IPlane e q
  let N := mfderiv IPlane SphereModel e.symm (e q)
  have hInv : e.symm ∘ e =ᶠ[𝓝 q] id := by
    filter_upwards [e.open_source.mem_nhds heq] with z hz
    exact e.left_inv hz
  have hRight (w : E2) : N (M w) = w := by
    have h := mfderiv_comp_apply q (e.symm.mdifferentiableAt (by simp) heT)
      (e.mdifferentiableAt (by simp) heq) w
    rw [hInv.mfderiv_eq,mfderiv_id] at h
    exact h.symm
  let F := mfderiv IPlane JFour (S ∘ e.symm) (e q)
  have hF (z : ℂ) : F z = mfderiv SphereModel JFour S q (N z) := by
    exact mfderiv_comp_apply_of_eq (e q) (hS.mdifferentiableAt (by simp))
      (e.symm.mdifferentiableAt (by simp) heT) (e.left_inv heq) z
  have hQ (w : E2) : Q (0,w) = mfderiv SphereModel JFour S q (K w) := by
    change mfderiv CornerModel JFour G.chart.symm (G.chart p) (0,w) = _
    rw [hp,hCread]
    exact hColumn w
  have hQF (w : E2) : Q (0,w) = F (M (K w)) := by
    have hCancel := congrArg (fun v : E2 => mfderiv SphereModel JFour S q v) (hRight (K w))
    exact (hQ w).trans (((hF (M (K w))).trans hCancel).symm)
  have hRead (w : E2) : B (Q (0,w)) = (D (M (K w)),0) := by
    rw [hQF]
    apply Prod.ext
    · change (mfderiv JFour TubeModel Φ.symm p (F (M (K w)))).1 =
        (mfderiv JFour TubeModel Φ.symm ((S ∘ e.symm) (e q)) (F (M (K w)))).1
      rw [hp,show (S ∘ e.symm) (e q) = S q from hAt]
    · change (mfderiv JFour TubeModel Φ.symm p (F (M (K w)))).2 = 0
      rw [show p = (S ∘ e.symm) (e q) from hp.trans hAt.symm]
      exact (hOverlap.2.2.2.2.2 _).mpr ⟨M (K w),rfl⟩
  let L : ℂ →L[ℝ] ℂ := M.comp (K.toContinuousLinearMap.comp
    sphereComplexCoordinates.symm.toContinuousLinearMap)
  have hFactor : T = D.comp L := by
    apply ContinuousLinearMap.ext
    intro z
    change (B (Q (0,sphereComplexCoordinates.symm z))).1 = D (M (K (sphereComplexCoordinates.symm z)))
    have hFirst := congrArg (fun v : ℂ × ℂ => v.1) (hRead (sphereComplexCoordinates.symm z))
    exact hFirst
  refine ⟨hp,hpC,hpT,hκSrc,heq,K,?_,hRead,hFactor,?_⟩
  · rw [hκRead]
    exact hK
  · rw [hFactor]
    exact LinearMap.det_comp D.toLinearMap L.toLinearMap

end Poincare4D.ActualNativeWhitneyLowerSignTransport
#print axioms Poincare4D.ActualNativeWhitneyLowerSignTransport.nativeWhitneyLowerSignTransportTarget_holds
