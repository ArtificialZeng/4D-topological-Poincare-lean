import NativeWhitneyLowerOverlapQuotientLiteral
import NativeWhitneyLowerCornerTransitionCore
import NativeWhitneyMiddleSphereLiftCore
import NativeWhitneyOriginalCornerColumnSheet

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyLowerOverlapQuotient
open ManifoldRelativeImmersion (IPlane JFour)
open WholeWhitneyCollar (Plane planeModel)
open ActualOpenEdgeWhitney (VFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyLensSeamCoordinates (seamTime)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualNativeWhitneyOriginalCornerColumn (nativeWhitneyOriginalCornerSheetColumnTarget_holds)
open ActualNativeWhitneyLowerCornerTransition (nativeWhitneyLowerCornerTransitionTarget_holds)
open ActualNativeWhitneyMiddleSphereLift (nativeWhitneyMiddleSphereLiftTarget_holds)

theorem nativeWhitneyLowerOverlapQuotientTarget_holds :
    nativeWhitneyLowerOverlapQuotientTarget := by
  intro X _ _ _ _ S g R Γ Δ G₀ G₁ β P η δ e Φ W U ρ l u ν hS hg hRank heSrc hΓ hDom
    hδ hSubEdge hSubTube γ H₀ H₁ hChart hReg hJet hClean rev G hPure t ht z B L p v V m a
  obtain ⟨htJ,_,_,_,_,hCorner,_,_,_,_,_,hPH,_,_,_,_,hvQ,_⟩ := hPure t ht
  have hP : P z = p := hPH
  let s := seamTime rev t
  have hs : s ∈ ball (0 : ℝ) G.radius := hCorner.1
  have htM := hSubTube htJ
  have hRead := nativeWhitneyMiddleSphereLiftTarget_holds X S Γ e Φ W U ρ l u P ν
    (η/2) (1-η/2) (originalJetLower η) (originalJetUpper η) δ
    hS hRank heSrc hΓ hDom hδ hSubEdge hSubTube hChart hReg
    (fun p hp => (hJet.target_and_sheet p hp).1)
    (fun t _ => hJet.normal_ne_zero t) hJet.axis_and_jet
  obtain ⟨hLong,_,hmL,_,_,hmQ⟩ := hRead.2 t htJ
  obtain ⟨_,hpΦ,_,hpT,_,hSphere,_,_,_,_,_,_⟩ :=
    nativeWhitneyLowerCornerTransitionTarget_holds X S g R Γ Δ rev G e Φ W U ρ l u t
      hS hRank heSrc hΓ hDom htM hChart hs
  obtain ⟨_,_,hBD,_⟩ := (hClean t htJ).2.2.2
  have hvL := (nativeWhitneyOriginalCornerSheetColumnTarget_holds X S g R Γ Δ rev G
    hS hg hRank s hs).1
  have hTime : seamTime rev s = t := by cases rev <;> simp [s,seamTime]
  rw [hTime] at hvL
  let T : VFour →L[ℝ] (ℂ × ℂ) := mfderiv JFour TubeModel Φ.symm p
  let F : (ℂ × ℂ) →L[ℝ] VFour := mfderiv TubeModel JFour Φ (γ t,0)
  let D : Plane →L[ℝ] VFour := mfderiv planeModel JFour P z
  have hT : Injective T :=
    ((Φ.symm.isLocalDiffeomorphAt JFour TubeModel ∞ hpT).isInvertible_mfderiv (by simp)).injective
  have h2 : (T v).2 = 0 := (hSphere v).mpr hvL
  have hSrc : (γ t,0) ∈ Φ.source := by
    rw [hChart.2.2.1]
    exact ⟨(hChart.2.2.2.2.2.2.2.2 t htM).1, mem_ball_self hChart.1⟩
  have hInv : Φ.symm ∘ Φ =ᶠ[𝓝 (γ t,0)] id := by
    filter_upwards [Φ.open_source.mem_nhds hSrc] with x hx
    exact Φ.left_inv hx
  have hTF (x : ℂ × ℂ) : T (F x) = x := by
    have h := mfderiv_comp_apply_of_eq (γ t,0)
      (Φ.symm.mdifferentiableAt (by simp) hpT)
      (Φ.mdifferentiableAt (by simp) hSrc) hpΦ.symm x
    rw [hInv.mfderiv_eq,mfderiv_id] at h
    exact h.symm
  have hTV : T (D (1,0)) = (V,0) :=
    (congrArg T (show D (1,0) = F (V,0) from hLong)).trans (hTF (V,0))
  have hTm : T m = (Complex.I * V,0) := hTF (Complex.I * V,0)
  have hV : V ≠ 0 := hChart.2.2.2.2.2.2.2.1 t htM
  let r := ((T v).1 / V).re
  have hComplex : r • V + a • (Complex.I * V) = (T v).1 := by
    let c := (T v).1 / V
    have hExpand : (c.re : ℂ) + (c.im : ℂ) * Complex.I = c := by
      apply Complex.ext <;> simp
    change c.re • V + c.im • (Complex.I * V) = _
    rw [Complex.real_smul,Complex.real_smul]
    calc
      _ = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) * V := by ring
      _ = _ := by rw [hExpand]; exact div_mul_cancel₀ _ hV
  have hv : v = r • D (1,0) + a • m := by
    apply hT
    rw [map_add,map_smul,map_smul,hTV,hTm]
    exact Prod.ext hComplex.symm (by simpa using h2)
  have hDB : D (1,0) ∈ B := by
    rw [show B = D.range from hBD]
    exact ⟨(1,0),rfl⟩
  have hZero : B.mkQ (D (1,0)) = 0 := (Submodule.Quotient.mk_eq_zero B).mpr hDB
  have hEq : B.mkQ v = a • B.mkQ m := by
    rw [hv,map_add,map_smul,map_smul,hZero,smul_zero,zero_add]
  have hm : B.mkQ m ≠ 0 := by
    rw [show B = D.range from hBD]
    exact hmQ
  have ha : a ≠ 0 := by
    intro ha
    have hsmul : a • B.mkQ m = 0 := by
      calc
        _ = (0 : ℝ) • B.mkQ m := congrArg (fun c : ℝ => c • B.mkQ m) ha
        _ = _ := zero_smul ℝ _
    exact hvQ (hEq.trans hsmul)
  exact ⟨ha,hm,hEq,⟨m,hmL,rfl⟩⟩

end Poincare4D.ActualNativeWhitneyLowerOverlapQuotient
#print axioms Poincare4D.ActualNativeWhitneyLowerOverlapQuotient.nativeWhitneyLowerOverlapQuotientTarget_holds
