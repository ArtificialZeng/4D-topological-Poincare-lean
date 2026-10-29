import IncomingChildInverseTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Function Filter Metric Topology
open scoped ContDiff
open ThreeStageSmoothAtlas
open FiniteKinkPorts (outerRadius)

/-- Differentiate the actual local inverse identity on its open window; the
forward child determinant supplies the inverse sign rather than assuming it. -/
theorem childInverseWindowOrientationTarget_holds : childInverseWindowOrientationTarget := by
  intro nC m δ c hδ q hwin hR
  let F := childCoord nC m δ
  let Q := childInvJ nC m δ c
  have hdom : F q ∈ childDomJ c := childCoord_mem_domJ nC m δ hwin hR
  have hQ : DifferentiableAt ℝ Q (F q) :=
    ((contDiffOn_childInvJ nC m δ c).contDiffAt ((isOpen_childDomJ c).mem_nhds hdom)).differentiableAt (by simp)
  have hF : DifferentiableAt ℝ F q := (contDiff_childCoord nC m δ).differentiable (by simp) q
  let W : Set (ℂ × ℂ) := {y | |2*Real.pi*y.1.re-c| < Real.pi/2 ∧ y.1.im < outerRadius nC}
  have hWo : IsOpen W :=
    (isOpen_lt ((continuous_const.mul (Complex.continuous_re.comp continuous_fst)).sub continuous_const).abs
      continuous_const).inter (isOpen_lt (Complex.continuous_im.comp continuous_fst) continuous_const)
  have hEq : (Q ∘ F) =ᶠ[𝓝 q] id := by
    filter_upwards [hWo.mem_nhds (show q ∈ W from ⟨hwin,hR⟩)] with y hy
    exact childInvJ_childCoord nC m hδ (hy.1.trans (half_lt_self Real.pi_pos)) hy.2
  have hD := hEq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp q hQ hF,fderiv_id] at hD
  have hMul := congrArg (fun L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) => LinearMap.det L.toLinearMap) hD
  change LinearMap.det ((fderiv ℝ Q (F q)).toLinearMap.comp (fderiv ℝ F q).toLinearMap) =
    LinearMap.det (LinearMap.id : (ℂ × ℂ) →ₗ[ℝ] (ℂ × ℂ)) at hMul
  rw [LinearMap.det_comp,LinearMap.det_id] at hMul
  have hp : 0 < LinearMap.det (fderiv ℝ F q).toLinearMap :=
    child_coordinate_det_positive nC m δ q hδ (sub_pos.mpr hR)
  exact (mul_pos_iff_of_pos_right hp).mp (by rw [hMul]; exact zero_lt_one)

/-- The two exact PHYSICAL transition signs of Incoming.compat_child, on
EVERY actual original incoming child/junction intersection. -/
theorem incomingChildJunctionSignsTarget_holds : incomingChildJunctionSignsTarget := by
  intro T w j b p q h
  have hp := Incoming.child_j T w j p q h
  have hδ := Incoming.seamDelta_pos T w
  have hr := Incoming.jR_lt T w j q.property
  constructor
  · rw [hp.2]
    exact childInverseWindowOrientationTarget_holds _ _ _ _ hδ q.val (Incoming.jWin T w j q.property) hr
  · exact child_coordinate_det_positive _ _ _ q.val hδ (sub_pos.mpr hr)

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.childInverseWindowOrientationTarget_holds
#print axioms Poincare4D.ActualOriginalIncomingOrientation.incomingChildJunctionSignsTarget_holds
