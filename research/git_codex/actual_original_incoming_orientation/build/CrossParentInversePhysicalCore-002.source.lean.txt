import CrossParentPhysicalTarget
import IncomingSeamInverseCalculusCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Function Filter Topology
open scoped ContDiff
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (Ambient normalRadius)

theorem det_fderiv_portMap_eq_one {n : ℕ} (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) :
    LinearMap.det (portMap sign a).toLinearMap = 1 := by
  rcases a with ⟨k,b⟩
  cases b
  · exact LinearMap.det_id
  · exact PlumbingPushOffLocalSigns.det_signedSwap (sign k)

theorem det_fderiv_patchCoord_eq_one {n : ℕ} (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) (p : Ambient) :
    LinearMap.det (fderiv ℝ (patchCoord sign a) p).toLinearMap = 1 := by
  have he : patchCoord sign a = fun x => portMap sign a x-portMap sign a (FiniteKinkPorts.center a,0) := by
    funext x
    have hx : (x.1-FiniteKinkPorts.center a,x.2) = x-(FiniteKinkPorts.center a,0) := by ext <;> simp
    rw [patchCoord,hx,map_sub]
  rw [he,((portMap sign a).hasFDerivAt.sub_const _).fderiv]
  exact det_fderiv_portMap_eq_one sign a

theorem det_fderiv_patchCoordInv_eq_one {n : ℕ} (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n) (p : Ambient) :
    LinearMap.det (fderiv ℝ (patchCoordInv sign a) p).toLinearMap = 1 := by
  change LinearMap.det (fderiv ℝ (fun x => portMap sign a x+(FiniteKinkPorts.center a,0)) p).toLinearMap = 1
  rw [((portMap sign a).hasFDerivAt.add_const _).fderiv]
  exact det_fderiv_portMap_eq_one sign a

theorem incomingCrossParentInverseOrientationTarget_holds : incomingCrossParentInverseOrientationTarget := by
  intro T v D q hq him
  let F := crossParent (T.sign 0 (T.children 0 v).1 (T.children 0 v).2)
  let Q := crossParentInv (T.sign 0 (T.children 0 v).1 (T.children 0 v).2) D.c₁ D.c₂
  let U := crossSrc D.V (Incoming.crossEps D) ∩ {q : Ambient | q.1.im<0}
  have hUo : IsOpen U := (isOpen_crossSrc D.hV _).inter isOpen_imneg
  have hp : 0 < LinearMap.det (fderiv ℝ F q).toLinearMap := by
    apply ActualCrossParentPositiveDeterminant.crossParentCoordinateOrientationTarget_holds _ q him
    have hf := Incoming.cross_facts D hq
    norm_num [normalRadius] at ⊢
    linarith [(abs_lt.mp hf.2.2.1).1]
  refine ⟨?_,hp⟩
  apply inverse_det_positive_of_actual_germ F Q q ((cda_crossParent _ him.ne).differentiableAt (by simp))
  · exact ((Incoming.contDiffOn_crossParentInvD D).contDiffAt
      ((Incoming.isOpen_negImage D).mem_nhds ⟨q,⟨hq,him⟩,rfl⟩)).differentiableAt (by simp)
  · filter_upwards [hUo.mem_nhds ⟨hq,him⟩] with y hy
    exact Incoming.crossParentInv_crossParent D hy.1 hy.2.le
  · exact hp

theorem oldCrossParentInverseOrientationTarget_holds : oldCrossParentInverseOrientationTarget := by
  intro T v D q hq him
  let F := crossParent (T.sign 1 (T.children 1 v).1 (T.children 1 v).2)
  let Q := crossParentInv (T.sign 1 (T.children 1 v).1 (T.children 1 v).2) D.c₁ D.c₂
  let U := crossSrc D.V (crossEps D) ∩ {q : Ambient | q.1.im<0}
  have hUo : IsOpen U := (isOpen_crossSrc D.hV _).inter isOpen_imneg
  have hp : 0 < LinearMap.det (fderiv ℝ F q).toLinearMap := by
    apply ActualCrossParentPositiveDeterminant.crossParentCoordinateOrientationTarget_holds _ q him
    have hf := cross_facts D hq
    norm_num [normalRadius] at ⊢
    linarith [(abs_lt.mp hf.2.2.1).1]
  refine ⟨?_,hp⟩
  apply inverse_det_positive_of_actual_germ F Q q ((cda_crossParent _ him.ne).differentiableAt (by simp))
  · exact ((contDiffOn_crossParentInvD D).contDiffAt
      ((isOpen_negImage D).mem_nhds ⟨q,⟨hq,him⟩,rfl⟩)).differentiableAt (by simp)
  · filter_upwards [hUo.mem_nhds ⟨hq,him⟩] with y hy
    exact crossParentInv_crossParent D hy.1 hy.2.le
  · exact hp

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.incomingCrossParentInverseOrientationTarget_holds
#print axioms Poincare4D.ActualOriginalIncomingOrientation.oldCrossParentInverseOrientationTarget_holds
