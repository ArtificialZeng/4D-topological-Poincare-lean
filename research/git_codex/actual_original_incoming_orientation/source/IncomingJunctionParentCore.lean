import IncomingJunctionParentTarget
import IncomingSeamInverseCalculusCore
import IncomingParentDeterminantCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Function Filter Metric Topology
open scoped ContDiff
open ThreeStageSmoothAtlas

/-- A real continuous nonzero determinant cannot change its sign on the actual connected source. -/
theorem positive_on_connected_of_nonzero (U : Set (ℂ × ℂ)) (hU : IsPreconnected U)
    (f : (ℂ × ℂ) → ℝ) (hf : ContinuousOn f U) (hn : ∀ q ∈ U, f q ≠ 0)
    (x : ℂ × ℂ) (hx : x ∈ U) (hp : 0 < f x) : ∀ q ∈ U, 0 < f q := by
  intro q hq
  by_contra h
  obtain ⟨z,hz,hzero⟩ := hU.intermediate_value hq hx hf ⟨le_of_not_gt h,hp.le⟩
  exact hn z hz hzero

/-- Full parent sign on the exact original incoming junction half. -/
theorem incomingJunctionParentOrientationTarget_holds : incomingJunctionParentOrientationTarget := by
  intro T v j
  let η := Incoming.jEta T v j
  let F := Incoming.jParent T v j
  let U := Incoming.jSW T v j ∩ {q : ℂ × ℂ | q.1.im < 0}
  have hη : 0 < η := Incoming.jEta_pos T v j
  have hηle : η ≤ 1/32 := Incoming.jEta_le T v j
  have hδ : 0 < Incoming.seamDelta T v := Incoming.seamDelta_pos T v
  have hUo : IsOpen U := isOpen_jPar _ _ j
  have hUc : IsPreconnected U := (convex_jPar _ _ j).isPreconnected
  obtain ⟨Q,hQ,hQl⟩ := Incoming.jParentQ T v j
  have hF : ∀ q ∈ U, DifferentiableAt ℝ F q := by
    intro q hq
    exact (Incoming.cda_jParent T v j hq.1 hq.2).differentiableAt (by simp)
  have hn : ∀ q ∈ U, LinearMap.det (fderiv ℝ F q).toLinearMap ≠ 0 := by
    intro q hq
    have hEq : (Q ∘ F) =ᶠ[𝓝 q] id := by
      filter_upwards [hUo.mem_nhds hq] with y hy
      exact hQl y hy
    have hD := hEq.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp q ((hQ q hq).differentiableAt (by simp)) (hF q hq),fderiv_id] at hD
    have hMul := congrArg (fun L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) => LinearMap.det L.toLinearMap) hD
    change LinearMap.det ((fderiv ℝ Q (F q)).toLinearMap.comp (fderiv ℝ F q).toLinearMap) =
      LinearMap.det (LinearMap.id : (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ)) at hMul
    rw [LinearMap.det_comp,LinearMap.det_id] at hMul
    intro hz
    rw [hz,mul_zero] at hMul
    exact zero_ne_one hMul
  have hc : ContinuousOn (fun q => LinearMap.det (fderiv ℝ F q).toLinearMap) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      ((Incoming.contDiffOn_jParent T v j).continuousOn_fderiv_of_isOpen hUo (by simp))
  let x : ℂ × ℂ := (⟨jTau j-jSide j*η/2,-η/2⟩,0)
  have hx : x ∈ U := by
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · cases j <;> simp [x,jTau,jSide,abs_lt] <;> constructor <;> linarith
    · simp [x,abs_lt]
      constructor <;> linarith
    · simpa [x] using hδ
    · dsimp [x]
      linarith
  have hside : jSide j*(x.1.re-jTau j)<0 := by
    cases j <;> simp [x,jTau,jSide] <;> linarith
  have heq : F =ᶠ[𝓝 x] (fun q => parentCoord (T.sign 0 (T.children 0 v).1) (T.children 0 v).2 (q+jLift j)) := by
    have ho : IsOpen {q : ℂ × ℂ | q.1.im<0 ∧ jSide j*(q.1.re-jTau j)<0} := by
      exact (isOpen_lt (Complex.continuous_im.comp continuous_fst) continuous_const).inter
        (isOpen_lt (show Continuous (fun q : ℂ × ℂ => jSide j*(q.1.re-jTau j)) by fun_prop) continuous_const)
    filter_upwards [ho.mem_nhds ⟨hx.2,hside⟩] with q hq
    change jDisk _ _ (jPolar _ j q) = _
    rw [← jPolarC_of_neg _ _ hq.1]
    unfold jPolarC
    rw [jWC_out j hq.2.le,one_smul,add_sub_cancel]
    exact jDisk_jOut _ _ j q
  have hseed : 0 < LinearMap.det (fderiv ℝ F x).toLinearMap := by
    rw [heq.fderiv_eq]
    have hP := (contDiff_parentCoord (T.sign 0 (T.children 0 v).1) (T.children 0 v).2).differentiable (by simp) (x+jLift j)
    have hshift : HasFDerivAt (fun q : ℂ × ℂ => q+jLift j) (ContinuousLinearMap.id ℝ _) x := by
      simpa using (hasFDerivAt_id x).add_const (jLift j)
    have hDer : HasFDerivAt (fun q => parentCoord (T.sign 0 (T.children 0 v).1) (T.children 0 v).2 (q+jLift j))
        (fderiv ℝ (parentCoord (T.sign 0 (T.children 0 v).1) (T.children 0 v).2) (x+jLift j)) x := by
      simpa only [Function.comp_def,ContinuousLinearMap.comp_id] using hP.hasFDerivAt.comp x hshift
    rw [hDer.fderiv]
    apply parent_coordinate_det_positive
    · cases j <;> simp [x,jLift,jTau,jSide] <;> constructor <;> linarith
    · simp [x,jLift]
    · cases j <;> simp [x,jLift,GlobalSelfPlumbing.normalRadius] <;> linarith
  exact positive_on_connected_of_nonzero U hUc _ hc hn x hx hseed

/-- The SAME actual image inverse inherits the positive determinant by the true left inverse germ. -/
theorem incomingJunctionParentInverseOrientationTarget_holds : incomingJunctionParentInverseOrientationTarget := by
  intro T v j
  obtain ⟨Q,hOpen,hQ,hQl⟩ := Incoming.jParent_inverse T v j
  let U := Incoming.jSW T v j ∩ {q : ℂ × ℂ | q.1.im<0}
  have hUo : IsOpen U := isOpen_jPar _ _ j
  refine ⟨Q,hQ,hQl,?_⟩
  intro q hq
  apply inverse_det_positive_of_actual_germ
  · exact (Incoming.cda_jParent T v j hq.1 hq.2).differentiableAt (by simp)
  · exact (hQ.contDiffAt (hOpen.mem_nhds ⟨q,hq,rfl⟩)).differentiableAt (by simp)
  · filter_upwards [hUo.mem_nhds hq] with y hy
    exact hQl y hy
  · exact incomingJunctionParentOrientationTarget_holds T v j q hq

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.incomingJunctionParentOrientationTarget_holds
#print axioms Poincare4D.ActualOriginalIncomingOrientation.incomingJunctionParentInverseOrientationTarget_holds
