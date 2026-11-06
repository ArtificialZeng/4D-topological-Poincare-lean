import NativeWhitneySphereChartSignLiteral

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneySphereChartSign
open ManifoldRelativeImmersion (IPlane)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualSmoothMorseNormalProducts (E2 E3 cellBoundary3_val_smooth)
open ActualCompressionCapSign (positiveFrame inclusionD outwardDet)
open ActualNativeChartMixedCoefficient (complexCoordinateFrame coordinate_outward_cross)
open ActualNativeSpherePositiveFrame (spherePositiveFrameExistsTarget_holds)
open ActualFramingCoordinateNaturality (real_det_formula)

private theorem forward_inverse_derivative (e : NativeSphereChart) (p : CellBoundary 3)
    (hp : p ∈ e.source) (w : ℂ) :
    mfderiv SphereModel IPlane e p (mfderiv IPlane SphereModel e.symm (e p) w) = w := by
  have hz := e.map_source hp
  have hInv : e ∘ e.symm =ᶠ[𝓝 (e p)] id := by
    filter_upwards [e.open_target.mem_nhds hz] with z hzo
    exact e.right_inv hzo
  have h := mfderiv_comp_apply_of_eq (e p) (e.mdifferentiableAt (by simp) hp)
    (e.symm.mdifferentiableAt (by simp) hz) (e.left_inv hp) w
  rw [hInv.mfderiv_eq,mfderiv_id] at h
  exact h.symm

private theorem outward_determinant_product (e : NativeSphereChart) (p : CellBoundary 3)
    (hp : p ∈ e.source) (u w : E2) :
    (complexCoordinateFrame (mfderiv SphereModel IPlane e p) u w).det *
        sphereChartOutwardDet e p = outwardDet p (inclusionD p u) (inclusionD p w) := by
  let A : E2 →L[ℝ] ℂ := mfderiv SphereModel IPlane e p
  let B : ℂ →L[ℝ] E2 := mfderiv IPlane SphereModel e.symm (e p)
  have hunit : (complexCoordinateFrame A (B 1) (B Complex.I)).det = 1 := by
    have h₁ : A (B 1) = (1 : ℂ) := forward_inverse_derivative e p hp 1
    have hI : A (B Complex.I) = Complex.I := forward_inverse_derivative e p hp Complex.I
    unfold complexCoordinateFrame
    rw [h₁,hI]
    simp [Matrix.det_fin_two]
  have h := coordinate_outward_cross p A u w (B 1) (B Complex.I)
  rwa [hunit, one_mul] at h

private theorem outward_determinant_nonzero (e : NativeSphereChart) (p : CellBoundary 3)
    (hp : p ∈ e.source) : sphereChartOutwardDet e p ≠ 0 := by
  obtain ⟨u,w,hPos⟩ := spherePositiveFrameExistsTarget_holds p
  intro hZero
  have hProd := outward_determinant_product e p hp u w
  rw [hZero,mul_zero] at hProd
  exact (ne_of_gt hPos) hProd.symm

private theorem positive_frame_coordinate_sign (e : NativeSphereChart) (p : CellBoundary 3)
    (hp : p ∈ e.source) (u w : E2) (hPos : positiveFrame p u w) :
    ((SignType.sign (complexCoordinateFrame (mfderiv SphereModel IPlane e p) u w).det : SignType) : ℤ) =
      sphereChartOutwardSign e p := by
  have hProd := outward_determinant_product e p hp u w
  have h : 0 < (complexCoordinateFrame (mfderiv SphereModel IPlane e p) u w).det *
      sphereChartOutwardDet e p := hProd ▸ hPos
  rcases mul_pos_iff.mp h with ⟨hδ,hq⟩ | ⟨hδ,hq⟩
  · rw [sphereChartOutwardSign, sign_pos hδ, sign_pos hq]
  · rw [sphereChartOutwardSign, sign_neg hδ, sign_neg hq]

private theorem outward_determinant_continuousOn (e : NativeSphereChart) :
    ContinuousOn (sphereChartOutwardDet e) e.source := by
  let f : ℂ → E3 := (Subtype.val : CellBoundary 3 → E3) ∘ e.symm
  have hf : ContDiffOn ℝ ∞ f e.target :=
    (cellBoundary3_val_smooth.comp_contMDiffOn e.symm.contMDiffOn).contDiffOn
  have hD := hf.continuousOn_fderiv_of_isOpen e.open_target (by simp)
  let v (w : ℂ) (p : CellBoundary 3) := fderiv ℝ f (e p) w
  have hv (w : ℂ) : ContinuousOn (v w) e.source :=
    (hD.clm_apply continuousOn_const).comp e.contMDiffOn.continuousOn (fun _ hp => e.map_source hp)
  have hRead (p : CellBoundary 3) (hp : p ∈ e.source) (w : ℂ) :
      v w p = inclusionD p (mfderiv IPlane SphereModel e.symm (e p) w) := by
    have h := mfderiv_comp_apply (e p) (cellBoundary3_val_smooth.mdifferentiableAt (by simp))
      (e.symm.mdifferentiableAt (by simp) (e.map_source hp)) w
    rw [mfderiv_eq_fderiv] at h
    let B : ℂ →L[ℝ] E2 := mfderiv IPlane SphereModel e.symm (e p)
    have hBase : e.symm (e p) = p := e.left_inv hp
    calc
      v w p = inclusionD (e.symm (e p)) (B w) := h
      _ = inclusionD p (B w) := congrArg (fun q => inclusionD q (B w)) hBase
  have hP (i : Fin 3) : ContinuousOn (fun p : CellBoundary 3 => p.val i) e.source :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp continuous_subtype_val).continuousOn
  have hV (w : ℂ) (i : Fin 3) : ContinuousOn (fun p => v w p i) e.source :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp_continuousOn (hv w)
  have hQ : ContinuousOn (fun p => outwardDet p (v 1 p) (v Complex.I p)) e.source := by
    simp only [outwardDet, Matrix.det_fin_three]
    fun_prop (disch := first | apply hP | apply hV)
  apply hQ.congr
  intro p hp
  change sphereChartOutwardDet e p = outwardDet p (v 1 p) (v Complex.I p)
  rw [hRead p hp 1,hRead p hp Complex.I]
  rfl

theorem nativeSphereChartOutwardSignTarget_holds : nativeSphereChartOutwardSignTarget := by
  intro e
  have hNZ := outward_determinant_nonzero e
  refine ⟨?_,?_,?_⟩
  · intro p hp
    refine ⟨hNZ p hp,?_⟩
    rcases lt_or_gt_of_ne (hNZ p hp) with hn | hp'
    · right
      rw [sphereChartOutwardSign,sign_neg hn,SignType.coe_neg_one]
    · left
      rw [sphereChartOutwardSign,sign_pos hp',SignType.coe_one]
  · rw [IsLocallyConstant.iff_eventually_eq]
    have hQ : Continuous (fun p : e.source => sphereChartOutwardDet e p.val) :=
      continuousOn_iff_continuous_domRestrict.mp (outward_determinant_continuousOn e)
    intro p
    rcases lt_or_gt_of_ne (hNZ p.val p.property) with hn | hp
    · have hN : ∀ᶠ q : e.source in 𝓝 p, sphereChartOutwardDet e q.val < 0 :=
        hQ.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hn)
      filter_upwards [hN] with q hq
      rw [sphereChartOutwardSign,sphereChartOutwardSign,sign_neg hq,sign_neg hn]
    · have hN : ∀ᶠ q : e.source in 𝓝 p, 0 < sphereChartOutwardDet e q.val :=
        hQ.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hp)
      filter_upwards [hN] with q hq
      rw [sphereChartOutwardSign,sphereChartOutwardSign,sign_pos hq,sign_pos hp]
  · intro p hp u w hPos
    exact ⟨outward_determinant_product e p hp u w,positive_frame_coordinate_sign e p hp u w hPos⟩

theorem nativeSphereChartTransitionSignTarget_holds : nativeSphereChartTransitionSignTarget := by
  intro a b p ha hb D
  obtain ⟨u,w,hPos⟩ := spherePositiveFrameExistsTarget_holds p
  let A : E2 →L[ℝ] ℂ := mfderiv SphereModel IPlane a p
  let B : ℂ →L[ℝ] E2 := mfderiv IPlane SphereModel b.symm (b p)
  have hA : A.IsInvertible :=
    (a.isLocalDiffeomorphAt SphereModel IPlane ∞ ha).isInvertible_mfderiv (by simp)
  have hB : B.IsInvertible :=
    (b.symm.isLocalDiffeomorphAt IPlane SphereModel ∞ (b.map_source hb)).isInvertible_mfderiv (by simp)
  obtain ⟨Ae,hAe⟩ := hA
  obtain ⟨Be,hBe⟩ := hB
  let T : ℂ →L[ℝ] ℂ := D
  have hT : T = (Be.trans Ae).toContinuousLinearMap := by
    change A.comp B = _
    rw [← hAe,← hBe]
    rfl
  have hDet : LinearMap.det D.toLinearMap = (complexCoordinateFrame A (B 1) (B Complex.I)).det := by
    change LinearMap.det T.toLinearMap = _
    have h (z : ℂ) : Be.trans Ae z = A (B z) := DFunLike.congr_fun hT.symm z
    calc
      LinearMap.det T.toLinearMap = LinearMap.det (Be.trans Ae : ℂ →ₗ[ℝ] ℂ) :=
        congrArg (fun L : ℂ →L[ℝ] ℂ => LinearMap.det L.toLinearMap) hT
      _ = (Be.trans Ae 1).re * (Be.trans Ae Complex.I).im -
          (Be.trans Ae Complex.I).re * (Be.trans Ae 1).im := real_det_formula (Be.trans Ae)
      _ = (complexCoordinateFrame A (B 1) (B Complex.I)).det := by
        rw [h 1,h Complex.I]
        simp [complexCoordinateFrame,Matrix.det_fin_two]
  have hCross := coordinate_outward_cross p A (B 1) (B Complex.I) u w
  rw [← hDet] at hCross
  have hQ : 0 < outwardDet p (inclusionD p u) (inclusionD p w) := hPos
  have hδ := positive_frame_coordinate_sign a p ha u w hPos
  change ((SignType.sign (complexCoordinateFrame A u w).det : SignType) : ℤ) = _ at hδ
  change LinearMap.det D.toLinearMap * outwardDet p (inclusionD p u) (inclusionD p w) =
    (complexCoordinateFrame A u w).det * sphereChartOutwardDet b p at hCross
  unfold sphereChartOutwardSign at hδ ⊢
  simpa only [sign_mul, SignType.coe_mul, sign_pos hQ, SignType.coe_one,
    mul_one, hδ] using
    congrArg (fun q : ℝ => ((SignType.sign q : SignType) : ℤ)) hCross

#print axioms nativeSphereChartOutwardSignTarget_holds
#print axioms nativeSphereChartTransitionSignTarget_holds
end Poincare4D.ActualNativeWhitneySphereChartSign
