import NativeWhitneyUpperGaugeBlockLiteral

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Module
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyUpperGaugeBlock
open ManifoldRelativeImmersion (JFour ICoord)
open ActualNativeChartGlobalSignBridge
  (actualChartOrientationGauge actualChartMatrix chartForwardFrame
    chartForwardFrame_det nativeToComplex native_frame_inverse_sign
    restrictedChartDerivative restrictedChartDerivative_apply nativeOrientationCorrection_unit)
open ActualNativeOrientationNextSpec (NativeFour nativeOrientationCorrection)

theorem upper_gauge_block_det (W : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)) (h T : ℂ →L[ℝ] ℂ)
    (hh : ∀ z : ℂ, W (z,0) = (h z,0))
    (hT : ∀ z : ℂ, (W (0,z)).2 = T z) :
    LinearMap.det W.toLinearMap = LinearMap.det h.toLinearMap * LinearMap.det T.toLinearMap := by
  classical
  let b := Complex.basisOneI
  let u : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ ℂ ℂ).comp
    (W.comp ((0 : ℂ →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ ℂ)))
  have hu (z : ℂ) : (W (0,z)).1 = u z := rfl
  have hm : LinearMap.toMatrix (b.prod b) (b.prod b) W.toLinearMap =
      Matrix.fromBlocks (LinearMap.toMatrix b b h.toLinearMap)
        (LinearMap.toMatrix b b u.toLinearMap) 0 (LinearMap.toMatrix b b T.toLinearMap) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [LinearMap.toMatrix_apply,Basis.prod_apply,Basis.prod_repr_inl,Basis.prod_repr_inr,
        hh,hu,hT]
  rw [←LinearMap.det_toMatrix (b.prod b),hm,Matrix.det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix b,LinearMap.det_toMatrix b]

private theorem complex_chart_inverse_right {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (p : X) (hp : p ∈ c.source) (w : ℂ × ℂ) :
    mfderiv JFour ICoord c p (mfderiv ICoord JFour c.symm (c p) w) = w := by
  have ht := c.map_source hp
  have hGerm : c ∘ c.symm =ᶠ[𝓝 (c p)] id := by
    filter_upwards [c.open_target.mem_nhds ht] with z hz
    exact c.right_inv hz
  have h := mfderiv_comp_apply_of_eq (c p) (c.mdifferentiableAt (by simp) hp)
    (c.symm.mdifferentiableAt (by simp) ht) (c.left_inv hp) w
  change mfderiv ICoord ICoord (c ∘ c.symm) (c p) w =
    mfderiv JFour ICoord c p (mfderiv ICoord JFour c.symm (c p) w) at h
  rw [hGerm.mfderiv_eq,mfderiv_id] at h
  exact h.symm

theorem actual_complex_chart_gauge_product {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (c d : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (p : X) (hc : p ∈ c.source) (hd : p ∈ d.source) :
    let W := (mfderiv JFour ICoord d p).comp (mfderiv ICoord JFour c.symm (c p))
    ((SignType.sign (LinearMap.det W.toLinearMap) : SignType) : ℤ) =
      actualChartOrientationGauge oX c p * actualChartOrientationGauge oX d p := by
  intro _W
  let W : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
    (mfderiv JFour ICoord d p).comp (mfderiv ICoord JFour c.symm (c p))
  change ((SignType.sign (LinearMap.det W.toLinearMap) : SignType) : ℤ) = _
  let U := restrictedChartDerivative c ⟨p,hc⟩
  let V := restrictedChartDerivative d ⟨p,hd⟩
  let C := chartForwardFrame c ⟨p,hc⟩
  let D := chartForwardFrame d ⟨p,hd⟩
  let A := C.symm.trans D
  have hInv (z : ℂ × ℂ) : mfderiv ICoord JFour c.symm (c p) z = U.symm z := by
    apply U.injective
    rw [U.apply_symm_apply]
    exact (restrictedChartDerivative_apply c ⟨p,hc⟩ _).trans
      (complex_chart_inverse_right c p hc z)
  have hConj : W.toLinearMap = nativeToComplex.toLinearEquiv.toLinearMap.comp
      (A.toLinearMap.comp nativeToComplex.toLinearEquiv.symm.toLinearMap) := by
    apply LinearMap.ext
    intro z
    change mfderiv JFour ICoord d p (mfderiv ICoord JFour c.symm (c p) z) =
      nativeToComplex (nativeToComplex.symm (V (U.symm
        (nativeToComplex (nativeToComplex.symm z)))))
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    exact (congrArg (fun w : NativeFour => mfderiv JFour ICoord d p w) (hInv z)).trans
      (restrictedChartDerivative_apply d ⟨p,hd⟩ _).symm
  have hDet : LinearMap.det W.toLinearMap = LinearMap.det A.toLinearMap :=
    (congrArg LinearMap.det hConj).trans (LinearMap.det_conj A.toLinearMap nativeToComplex.toLinearEquiv)
  have hDetA : LinearMap.det A.toLinearMap =
      LinearMap.det D.toLinearMap * LinearMap.det C.symm.toLinearMap := by
    change LinearMap.det (D.toLinearMap.comp C.symm.toLinearMap) = _
    rw [LinearMap.det_comp]
  have hCInv := native_frame_inverse_sign C
  have hCDet : LinearMap.det C.toLinearMap = (actualChartMatrix c p).det :=
    chartForwardFrame_det c ⟨p,hc⟩
  have hDDet : LinearMap.det D.toLinearMap = (actualChartMatrix d p).det :=
    chartForwardFrame_det d ⟨p,hd⟩
  rw [hDet,hDetA,sign_mul]
  simp only [SignType.coe_mul,hCInv,hCDet,hDDet,actualChartOrientationGauge]
  rcases nativeOrientationCorrection_unit oX p with h | h <;> rw [h] <;> ring

theorem upper_gauge_sign_of_blocks {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (c d : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (p : X) (hc : p ∈ c.source) (hd : p ∈ d.source)
    (h T : ℂ →L[ℝ] ℂ) (hBij : Bijective h)
    (hh : ∀ z : ℂ, ((mfderiv JFour ICoord d p).comp
      (mfderiv ICoord JFour c.symm (c p))) (z,0) = (h z,0))
    (hT : ∀ z : ℂ, (((mfderiv JFour ICoord d p).comp
      (mfderiv ICoord JFour c.symm (c p))) (0,z)).2 = T z) :
    realDetSign T =
      actualChartOrientationGauge oX c p * actualChartOrientationGauge oX d p * realDetSign h := by
  let W : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
    (mfderiv JFour ICoord d p).comp (mfderiv ICoord JFour c.symm (c p))
  have hDet : LinearMap.det W.toLinearMap = _ := upper_gauge_block_det W h T hh hT
  have hSign := actual_complex_chart_gauge_product oX c d p hc hd
  change ((SignType.sign (LinearMap.det W.toLinearMap) : SignType) : ℤ) = _ at hSign
  rw [hDet,sign_mul,SignType.coe_mul] at hSign
  change realDetSign h * realDetSign T = _ at hSign
  let E : ℂ ≃ₗ[ℝ] ℂ := LinearEquiv.ofBijective h.toLinearMap hBij
  have hNe : LinearMap.det h.toLinearMap ≠ 0 := E.isUnit_det'.ne_zero
  have hSquare : realDetSign h * realDetSign h = 1 := by
    unfold realDetSign
    rcases hNe.lt_or_gt with hn | hp
    · simp [sign_neg hn]
    · simp [sign_pos hp]
  calc
    realDetSign T = (realDetSign h * realDetSign h) * realDetSign T := by rw [hSquare,one_mul]
    _ = (realDetSign h * realDetSign T) * realDetSign h := by ring
    _ = _ := by rw [hSign]

end Poincare4D.ActualNativeWhitneyUpperGaugeBlock
