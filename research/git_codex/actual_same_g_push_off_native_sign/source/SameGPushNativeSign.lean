import SameGPushNativeCore
import ActualJetSigns
import ActualDeterminant

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGPushOffNativeSign
open Set Function Metric Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualNormalTransition ActualTriangularPlumbingIsotopy ActualOrientedPlumbingSigns

theorem native_inverse_det_product (B : ℂ ≃L[ℝ] ℂ) :
    LinearMap.det B.toLinearMap * LinearMap.det B.symm.toLinearMap=1 := by
  have h : B.toLinearMap.comp B.symm.toLinearMap=LinearMap.id := by
    ext v
    exact B.apply_symm_apply v
  rw [←LinearMap.det_comp,h,LinearMap.det_id]

/-- Sign of the determinant of the actual inverse real-linear operator. -/
theorem native_inverse_sign (B : ℂ ≃L[ℝ] ℂ) :
    nativeSign B.symm.toLinearMap=
      (if LinearMap.det B.toLinearMap<0 then (-1:ℤ) else 1) := by
  have hB : LinearMap.det B.toLinearMap≠0 := B.toLinearEquiv.isUnit_det'.ne_zero
  have hp : 0<LinearMap.det B.toLinearMap * LinearMap.det B.symm.toLinearMap := by
    rw [native_inverse_det_product]
    norm_num
  by_cases hneg : LinearMap.det B.toLinearMap<0
  · have hi : LinearMap.det B.symm.toLinearMap<0 := by
      rcases mul_pos_iff.mp hp with h|h
      · exact False.elim ((not_lt_of_ge h.1.le) hneg)
      · exact h.2
    unfold nativeSign
    rw [sign_neg hi,ite_eq_left hneg]
    rfl
  · have hpos : 0<LinearMap.det B.toLinearMap :=
      lt_of_le_of_ne (le_of_not_gt hneg) hB.symm
    have hi : 0<LinearMap.det B.symm.toLinearMap := by
      rcases mul_pos_iff.mp hp with h|h
      · exact h.2
      · exact False.elim ((not_lt_of_ge hpos.le) h.1)
    unfold nativeSign
    rw [sign_pos hi,ite_eq_right hneg]
    rfl

/-- The ambient orientation supplies consistency between the two actual
source orders. This conclusion is about native G quotient signs; no ambient
positivity of the selected free frame is asserted. -/
theorem sameGPushNativeSignTarget_holds : sameGPushNativeSignTarget := by
  intro X _ _ _ _ cap hd P G hfree oX i δ hδ
  obtain ⟨D⟩ := sameGPushNativeOperatorTarget_holds X cap hd P G hfree i δ hδ
  let : ContractibleSpace unitDisk :=
    (convex_closedBall (0:ℂ) 1).contractibleSpace ⟨0,mem_closedBall_self (by norm_num)⟩
  have hprod := actual_jet_sign_product P G.jets oX i
  have hsame : normalDet (G.jets.right i).change<0 ↔ normalDet (G.jets.left i).change<0 := by
    rcases mul_pos_iff.mp hprod with h|h
    · exact iff_of_false (not_lt_of_ge h.2.le) (not_lt_of_ge h.1.le)
    · exact iff_of_true h.2 h.1
  refine ⟨D,?_,?_,?_,?_⟩
  · rw [D.left_operator]
    exact (G.jets.right i).change.B.symm.toLinearEquiv.isUnit_det'.ne_zero
  · rw [D.right_operator]
    exact (G.jets.left i).change.B.symm.toLinearEquiv.isUnit_det'.ne_zero
  · rw [D.left_operator]
    have h := native_inverse_sign (G.jets.right i).change.B
    change nativeSign (G.jets.right i).change.B.symm.toLinearMap=
      (if normalDet (G.jets.right i).change<0 then (-1:ℤ) else 1) at h
    simpa only [hsame] using h
  · rw [D.right_operator]
    exact native_inverse_sign (G.jets.left i).change.B

end Poincare4D.ActualSameGPushOffNativeSign
#print axioms Poincare4D.ActualSameGPushOffNativeSign.sameGPushNativeSignTarget_holds
