import NativeWhitneyUpperOverlapBlendLiteral

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyUpperOverlapBlend
open WholeWhitneyCollar (Plane planeModel)
open ActualOpenEdgeWhitney (VFour)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)

private theorem upper_overlap_test_apply (ν z : ℂ) :
    upperOverlapTest ν z = (z / ν).im := by
  simp only [upperOverlapTest,add_apply,smul_apply,
    Complex.reCLM_apply,Complex.imCLM_apply,smul_eq_mul,div_eq_mul_inv,Complex.mul_im]
  ring

theorem nativeWhitneyUpperOverlapBlendTarget_holds :
    nativeWhitneyUpperOverlapBlendTarget := by
  intro X _ _ _ _ S g R Γ Δ rev G β Q η Φ ν hClasses hPure t ht z read B L N F vCorner vMiddle
  have htMiddle := (hPure t ht).1
  obtain ⟨_,_,_,_,_,hRange,_,_,hKernel,hAxis,hInward,_,_,hLift,hMiddleOutside⟩ :=
    hClasses t htMiddle
  let D : Plane →L[ℝ] VFour := mfderiv planeModel JFour Q z
  have hBD : B = D.range := hRange
  have hNL : N.ker = L := hKernel
  have hN0 : N (D (1,0)) = 0 := hAxis
  have hN1 : N (D (0,1)) = ν t := hInward
  have hNv : N vMiddle = Complex.I * ν t := hLift
  have hOut : B.mkQ vMiddle ∉ L.map B.mkQ := hMiddleOutside
  have hν : ν t ≠ 0 := by
    intro hν
    have hvZero : vMiddle = 0 := by
      change mfderiv TubeModel JFour Φ (Δ t,0) (0,Complex.I * ν t) = 0
      rw [hν,mul_zero]
      exact (mfderiv TubeModel JFour Φ (Δ t,0)).map_zero
    apply hOut
    rw [hvZero,map_zero]
    exact Submodule.zero_mem _
  have hF (w : VFour) : F w = (N w / ν t).im :=
    upper_overlap_test_apply (ν t) (N w)
  have hFB0 : F (D (1,0)) = 0 := by
    rw [hF,hN0,zero_div,Complex.zero_im]
  have hFB1 : F (D (0,1)) = 0 := by
    rw [hF,hN1,div_self hν,Complex.one_im]
  have hKillB (w : VFour) (hw : w ∈ B) : F w = 0 := by
    rw [hBD] at hw
    obtain ⟨q,hq⟩ := hw
    rw [←hq]
    let A : Plane →L[ℝ] ℝ := F.comp D
    change A q = 0
    have h0 : A (1,0) = 0 := hFB0
    have h1 : A (0,1) = 0 := hFB1
    have hqCoord : q = q.1 • ((1,0) : Plane) + q.2 • ((0,1) : Plane) := by
      apply Prod.ext <;> simp
    conv_lhs => rw [hqCoord]
    simp only [map_add,map_smul,h0,h1,smul_zero,add_zero]
  have hKillL (w : VFour) (hw : w ∈ L) : F w = 0 := by
    have hwN : w ∈ N.ker := hNL.symm ▸ hw
    change N w = 0 at hwN
    rw [hF,hwN,zero_div,Complex.zero_im]
  have hMid : F vMiddle = 1 := by
    rw [hF,hNv,mul_div_cancel_right₀ _ hν,Complex.I_im]
  refine ⟨hν,hF,hKillB,hKillL,hMid,?_⟩
  intro σ ε hε hPositive s hs v
  have hWeighted : ε * F v = (1-s)*(ε*F (σ • vCorner)) + s := by
    dsimp only [v]
    rcases hε with rfl | rfl <;>
      simp only [map_add,map_smul,smul_eq_mul,hMid] <;> ring
  have hSigned : 0 < ε * F v := by
    rw [hWeighted]
    by_cases heq : s = 1
    · rw [heq]
      norm_num
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr (lt_of_le_of_ne hs.2 heq)) hPositive) hs.1
  have hOutside : B.mkQ v ∉ L.map B.mkQ := by
    intro h
    obtain ⟨w,hw,hwq⟩ := Submodule.mem_map.mp h
    have hQ : B.mkQ (v-w) = 0 := by rw [map_sub,hwq,sub_self]
    have hZero := hKillB _ ((Submodule.Quotient.mk_eq_zero B).mp hQ)
    rw [map_sub,hKillL w hw,sub_zero] at hZero
    rw [hZero,mul_zero] at hSigned
    exact (lt_irrefl 0) hSigned
  refine ⟨hSigned,hOutside,?_⟩
  intro hZero
  apply hOutside
  rw [hZero]
  exact Submodule.zero_mem _

end Poincare4D.ActualNativeWhitneyUpperOverlapBlend
#print axioms Poincare4D.ActualNativeWhitneyUpperOverlapBlend.nativeWhitneyUpperOverlapBlendTarget_holds
