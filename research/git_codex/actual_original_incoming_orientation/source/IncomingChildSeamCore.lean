import IncomingSeamInverseCalculusCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Function Filter Metric Topology
open scoped ContDiff
open ThreeStageSmoothAtlas
open FiniteKinkPorts (outerRadius)

lemma child_lower_arc_mem_dom (nC : ℕ) (m : ℤ) (δ : ℝ) (q : ℂ × ℂ)
    (hre : q.1.re ∈ Ioo (1/2:ℝ) 1) (hR : q.1.im < outerRadius nC) :
    childCoord nC m δ q ∈ childDom := by
  change (childCoord nC m δ q).1 ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff]
  right
  have hpos : 0 < outerRadius nC-q.1.im := sub_pos.mpr hR
  have hb : (childCoord nC m δ q).1.im = (outerRadius nC-q.1.im)*Real.sin (2*Real.pi*q.1.re) := by
    change ((outerRadius nC-q.1.im)•eArg q.1.re).im = _
    rw [Complex.smul_im,eArg_eq,Complex.exp_ofReal_mul_I_im,smul_eq_mul]
  rw [hb]
  have hs : Real.sin (2*Real.pi*q.1.re) < 0 := by
    have hπ := Real.pi_pos
    have he : Real.sin (2*Real.pi*q.1.re) = -Real.sin (2*Real.pi-2*Real.pi*q.1.re) := by
      rw [Real.sin_two_pi_sub]
      ring
    rw [he,neg_lt_zero]
    apply Real.sin_pos_of_pos_of_lt_pi
    · nlinarith [hre.2]
    · nlinarith [hre.1]
  exact (mul_neg_of_pos_of_neg hpos hs).ne

theorem childInverseArcOrientationTarget_holds : childInverseArcOrientationTarget := by
  intro nC m δ hδ q hre hR
  let F := childCoord nC m δ
  let Q := childInv nC m δ
  have hDom := child_lower_arc_mem_dom nC m δ q hre hR
  have hQ : DifferentiableAt ℝ Q (F q) :=
    ((contDiffOn_childInv nC m δ).contDiffAt (isOpen_childDom.mem_nhds hDom)).differentiableAt (by simp)
  have hF : DifferentiableAt ℝ F q := (contDiff_childCoord nC m δ).differentiable (by simp) q
  let W : Set (ℂ × ℂ) := {y | y.1.re ∈ Ioo (1/2:ℝ) 1 ∧ y.1.im < outerRadius nC}
  have hWo : IsOpen W :=
    (isOpen_Ioo.preimage (Complex.continuous_re.comp continuous_fst)).inter
      (isOpen_lt (Complex.continuous_im.comp continuous_fst) continuous_const)
  have hEq : (Q ∘ F) =ᶠ[𝓝 q] id := by
    filter_upwards [hWo.mem_nhds (show q ∈ W from ⟨hre,hR⟩)] with y hy
    exact childInv_childCoord nC m hδ hy.1 hy.2
  exact inverse_det_positive_of_actual_germ F Q q hF hQ hEq
    (child_coordinate_det_positive nC m δ q hδ (sub_pos.mpr hR))

theorem incomingChildSeamSignsTarget_holds : incomingChildSeamSignsTarget := by
  intro T v b p q h
  have hp := Incoming.child_seam T v p q h
  have hδ := Incoming.seamDelta_pos T v
  have hr := Incoming.childR_lt T v q.property
  constructor
  · rw [hp.2]
    exact childInverseArcOrientationTarget_holds _ _ _ hδ q.val ⟨q.property.1,q.property.2.1⟩ hr
  · exact child_coordinate_det_positive _ _ _ q.val hδ (sub_pos.mpr hr)

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.childInverseArcOrientationTarget_holds
#print axioms Poincare4D.ActualOriginalIncomingOrientation.incomingChildSeamSignsTarget_holds
