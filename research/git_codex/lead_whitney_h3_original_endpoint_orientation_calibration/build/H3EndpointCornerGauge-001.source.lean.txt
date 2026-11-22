import H3UpperChartGauge

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (JFour ICoord)
open Poincare4D.H3.OriginalCorner (Four IFour LevelChart CornerChart detSign realDet)
open Poincare4D.ActualNativeChartGlobalSignBridge
  (actualChartOrientationGauge actualChartOrientationGauge_unit)
open Poincare4D.ActualNativeWhitneyUpperGaugeBlock (actual_complex_chart_gauge_product)

namespace Poincare4D.H3.OriginalNativeLens

def endpointRealSign (v : ℝ) : ℤ := (SignType.sign v : ℤ)

theorem endpointRealSign_eq_detSign {v : ℝ} (hv : v ≠ 0) :
    endpointRealSign v = detSign v := by
  rcases hv.lt_or_gt with hn | hp
  · simp [endpointRealSign,detSign,sign_neg hn,not_lt.mpr hn.le]
  · simp [endpointRealSign,detSign,sign_pos hp,hp]

theorem endpoint_real_sign_inv (x : ℝ) : endpointRealSign x⁻¹ = endpointRealSign x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [endpointRealSign,sign_neg h,sign_neg (inv_lt_zero.mpr h)]
  · simp [endpointRealSign]
  · simp [endpointRealSign,sign_pos h,sign_pos (inv_pos.mpr h)]

theorem endpoint_real_sign_mul (x y : ℝ) :
    endpointRealSign (x*y) = endpointRealSign x * endpointRealSign y := by
  simp only [endpointRealSign, sign_mul, SignType.coe_mul]

/-- Exchanging the two complex coordinates exchanges two pairs of real
basis vectors in the actual basis (1,I),(1,I). -/
theorem original_upper_complex_swap_det :
    LinearMap.det (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).toLinearEquiv.toLinearMap = 1 := by
  classical
  let b := Complex.basisOneI
  let F := ContinuousLinearEquiv.prodComm ℝ ℂ ℂ
  let a₀ : Fin 2 ⊕ Fin 2 := Sum.inl 0
  let a₁ : Fin 2 ⊕ Fin 2 := Sum.inl 1
  let b₀ : Fin 2 ⊕ Fin 2 := Sum.inr 0
  let b₁ : Fin 2 ⊕ Fin 2 := Sum.inr 1
  let τ := (Equiv.swap a₀ b₀).trans (Equiv.swap a₁ b₁)
  have hM : LinearMap.toMatrix (b.prod b) (b.prod b) F.toLinearEquiv.toLinearMap =
      (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).submatrix τ id := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [F,b,τ,a₀,a₁,b₀,b₁,Matrix.one_apply,Equiv.swap_apply_def,
        LinearMap.toMatrix_apply,Basis.prod_apply,Basis.prod_repr_inl,Basis.prod_repr_inr,
        Complex.coe_basisOneI,Complex.coe_basisOneI_repr]
  change LinearMap.det F.toLinearEquiv.toLinearMap = 1
  rw [←LinearMap.det_toMatrix (b.prod b),hM,Matrix.det_permute,Matrix.det_one,mul_one]
  rw [show Equiv.Perm.sign τ = 1 by
    rw [Equiv.Perm.sign_trans,Equiv.Perm.sign_swap (by simp [a₁,b₁]),
      Equiv.Perm.sign_swap (by simp [a₀,b₀])]
    simp]
  simp

section Chart
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- The literal corner/level transition at the recorded hit is the
inverse branch derivative followed by the even swap of the real blocks. -/
theorem original_corner_endpoint_level_transition
    {e : LevelChart (S := X)} {d a : ℂ → X} {q : X}
    (M : CornerChart e d a q) :
    let c := originalUpperCornerGaugeChart M.chart
    let σ := ContinuousLinearEquiv.prodComm ℝ ℂ ℂ
    q ∈ e.source ∧ q ∈ c.source ∧
    (mfderiv JFour ICoord c q).comp (mfderiv ICoord JFour e.symm (e q)) =
      σ.toContinuousLinearMap.comp M.derivative.symm.toContinuousLinearMap := by
  let c := originalUpperCornerGaugeChart M.chart
  let σ := ContinuousLinearEquiv.prodComm ℝ ℂ ℂ
  have hZero : (0 : Four) ∈ M.chart.source := by
    exact M.square_mem 0 (mem_ball_self M.radius_pos) 0 (mem_ball_self M.radius_pos)
  have hRange := M.chart.map_source hZero
  rw [M.center] at hRange
  have hSource : q ∈ e.source := by
    rw [M.chart_eq] at hRange
    exact hRange.1
  have hc : q ∈ c.source := (originalUpperCornerGaugeChart_source M.chart).symm ▸ hRange
  have hEq : (c ∘ e.symm) =ᶠ[𝓝 (e q)] σ ∘ M.branch.symm := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hSource)] with z hz
    change σ (M.chart.symm (e.symm z)) = σ (M.branch.symm z)
    rw [M.chart_eq]
    change σ (M.branch.symm (e (e.symm z))) = _
    exact congrArg (fun w : Four => σ (M.branch.symm w)) (e.right_inv hz)
  have hD : HasFDerivAt (σ ∘ M.branch.symm)
      (σ.toContinuousLinearMap.comp M.derivative.symm.toContinuousLinearMap) (e q) :=
    σ.toContinuousLinearMap.hasFDerivAt.comp (e q) M.inverse_derivative
  have hD' : HasMFDerivAt ICoord ICoord (σ ∘ M.branch.symm) (e q)
      (σ.toContinuousLinearMap.comp M.derivative.symm.toContinuousLinearMap) :=
    hD.hasMFDerivAt
  refine ⟨hSource,hc,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  have hComp := mfderiv_comp_apply_of_eq (e q) (c.mdifferentiableAt (by simp) hc)
    (e.symm.mdifferentiableAt (by simp) (e.map_source hSource)) (e.left_inv hSource) v
  have hRead : mfderiv ICoord ICoord (c ∘ e.symm) (e q) =
      σ.toContinuousLinearMap.comp M.derivative.symm.toContinuousLinearMap :=
    (hEq.mfderiv_eq).trans hD'.mfderiv
  exact hComp.symm.trans (DFunLike.congr_fun hRead v)

/-- The gauge of the same old upper corner at its actual hit, with no
orientation assumption on the surrounding level chart. -/
theorem original_corner_endpoint_gauge
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    {e : LevelChart (S := X)} {d a : ℂ → X} {q : X}
    (M : CornerChart e d a q) :
    actualChartOrientationGauge oX (originalUpperCornerGaugeChart M.chart) q =
      actualChartOrientationGauge oX e q * endpointRealSign (realDet M.derivative.toContinuousLinearMap) := by
  let c := originalUpperCornerGaugeChart M.chart
  let σ := ContinuousLinearEquiv.prodComm ℝ ℂ ℂ
  obtain ⟨he,hc,hRead⟩ := original_corner_endpoint_level_transition M
  change (mfderiv JFour ICoord c q).comp (mfderiv ICoord JFour e.symm (e q)) =
      σ.toContinuousLinearMap.comp M.derivative.symm.toContinuousLinearMap at hRead
  have hGauge := actual_complex_chart_gauge_product oX e c q he hc
  change endpointRealSign (LinearMap.det ((mfderiv JFour ICoord c q).comp
    (mfderiv ICoord JFour e.symm (e q))).toLinearMap) = _ at hGauge
  rw [hRead] at hGauge
  change endpointRealSign (LinearMap.det (σ.toLinearEquiv.toLinearMap.comp
    M.derivative.symm.toLinearEquiv.toLinearMap)) = _ at hGauge
  rw [LinearMap.det_comp,original_upper_complex_swap_det,one_mul] at hGauge
  change endpointRealSign (LinearMap.det M.derivative.toLinearEquiv.symm.toLinearMap) = _ at hGauge
  rw [LinearEquiv.det_coe_symm,endpoint_real_sign_inv] at hGauge
  change _ = actualChartOrientationGauge oX e q * actualChartOrientationGauge oX c q
    at hGauge
  change actualChartOrientationGauge oX c q = _
  rcases actualChartOrientationGauge_unit oX e q he with h | h
  · rw [h,one_mul] at hGauge ⊢
    exact hGauge.symm
  · rw [h,neg_one_mul] at hGauge ⊢
    calc
      actualChartOrientationGauge oX c q = -(-actualChartOrientationGauge oX c q) := (neg_neg _).symm
      _ = -endpointRealSign (realDet M.derivative.toContinuousLinearMap) :=
        congrArg (fun n : ℤ => -n) hGauge.symm

end Chart
end Poincare4D.H3.OriginalNativeLens
