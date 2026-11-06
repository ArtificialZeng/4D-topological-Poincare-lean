import NativeWhitneyMiddleQuotientLineLiteral
import EdgeTangentAlgebra

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyMiddleQuotientLine
open WholeWhitneyCollar (Plane planeModel)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualOpenEdgeWhitney (actual_edge_tangent_intersection quotient_sheet_image_finrank
  VFour)

theorem nativeWhitneyMiddleQuotientLineTarget_holds : nativeWhitneyMiddleQuotientLineTarget := by
  intro X _ _ _ _ sheet d W z Φ F t ν hOverlap hSource hF0 hΦ _hFS hd D N L v hD hAxis hIn hν
  let swap : Plane →L[ℝ] Plane :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let D' := D.comp swap
  let E : ℂ ≃L[ℝ] E2 := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let M := E.toContinuousLinearMap.comp N
  have hKer : M.ker = L := by
    ext w
    change E (N w) = 0 ↔ w ∈ L
    have h := hOverlap.2.2.2.2.2 w
    exact ⟨fun hw => h.mp (E.injective (hw.trans E.map_zero.symm)),
      fun hw => (congrArg E (h.mpr hw)).trans E.map_zero⟩
  have hDRange : D'.range = D.range := by
    ext w
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨(q.2,q.1),rfl⟩
    · rintro ⟨q,rfl⟩
      exact ⟨(q.2,q.1),rfl⟩
  have hIn' : M (D' (1,0)) = E ν := by
    change E (N (D (0,1))) = E ν
    rw [hIn]
  have hAxis' : M (D' (0,1)) = 0 := by
    change E (N (D (1,0))) = 0
    rw [hAxis,map_zero]
  have hν' : E ν ≠ 0 := fun h => hν (E.injective (h.trans E.map_zero.symm))
  have hInter' : D'.range ⊓ L = ℝ ∙ (D' (0,1)) := by
    rw [←hKer]
    exact actual_edge_tangent_intersection D' M hν' hIn' hAxis'
  have hInter : D.range ⊓ L = ℝ ∙ (D (1,0)) := by
    rw [hDRange] at hInter'
    exact hInter'
  have hLRank : Module.finrank ℝ L = 2 := by
    change Module.finrank ℝ (LinearMap.range (mfderiv IPlane JFour d z).toLinearMap) = 2
    rw [LinearMap.finrank_range_of_inj hd]
    change Module.finrank ℝ ℂ = 2
    exact Complex.finrank_real_complex
  have hAxisNe : D' (0,1) ≠ 0 := by
    intro h
    change D (1,0) = 0 at h
    have hEq : ((1,0) : Plane) = 0 := hD (h.trans D.map_zero.symm)
    exact one_ne_zero (congrArg Prod.fst hEq)
  let rank (K : Submodule ℝ VFour) := Module.finrank ℝ (L.map K.mkQ)
  have hRank' : rank D'.range = 1 :=
    quotient_sheet_image_finrank D' L hLRank hAxisNe hInter'
  have hRank : rank D.range = 1 := (congrArg rank hDRange).symm.trans hRank'
  have hRead : N v = Complex.I * ν := by
    let p : ℂ × ℂ := (z,0)
    have hInv : Φ.symm ∘ Φ =ᶠ[𝓝 p] id := by
      filter_upwards [Φ.open_source.mem_nhds hSource] with q hq
      exact Φ.left_inv hq
    have hComp := mfderiv_comp p
      (Φ.symm.mdifferentiableAt (by simp) (Φ.map_source hSource))
      (Φ.mdifferentiableAt (by simp) hSource)
    rw [hInv.mfderiv_eq,mfderiv_id] at hComp
    have h := DFunLike.congr_fun hComp (0,Complex.I * ν)
    change (0,Complex.I * ν) = mfderiv JFour TubeModel Φ.symm (Φ (z,0)) v at h
    have hBase : Φ (z,0) = F (t,0) := hΦ.trans hF0.symm
    rw [hBase,hF0] at h
    exact congrArg Prod.snd h.symm
  refine ⟨hInter,hRank,hRead,?_⟩
  intro hQ
  obtain ⟨q,hq⟩ := (Submodule.Quotient.mk_eq_zero D.range).mp hQ
  let p : Plane := q
  have hReadD : N (D p) = p.2 • ν := by
    let A : Plane →L[ℝ] ℂ := N.comp D
    change A p = p.2 • ν
    have hA : A (1,0) = 0 := hAxis
    have hB : A (0,1) = ν := hIn
    have h : p = p.1 • ((1,0) : Plane) + p.2 • ((0,1) : Plane) := by
      apply Prod.ext <;> simp
    conv_lhs => rw [h]
    simp only [map_add,map_smul,hA,hB,smul_zero,zero_add]
  have hEq : Complex.I * ν = (p.2 : ℂ) * ν := by
    have h := hRead.symm.trans ((congrArg N hq).symm.trans hReadD)
    simpa only [Complex.real_smul] using h
  have hIm := congrArg Complex.im (mul_right_cancel₀ hν hEq)
  exact one_ne_zero (by simpa only [Complex.I_im,Complex.ofReal_im] using hIm)

end Poincare4D.ActualNativeWhitneyMiddleQuotientLine
#print axioms Poincare4D.ActualNativeWhitneyMiddleQuotientLine.nativeWhitneyMiddleQuotientLineTarget_holds
