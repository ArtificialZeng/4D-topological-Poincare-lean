import SupportedTwoStageSDRTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSupportedTwoStageSDR
open Set Topology unitInterval

structure JoinedUnitFlows {Y : Type*} [TopologicalSpace Y] (F G : I × Y → Y) where
  homotopy : I × Y → Y
  joint_continuous : Continuous homotopy
  start : ∀ x,homotopy (0,x) = F (0,x)
  finish : ∀ x,homotopy (1,x) = G (1,x)
  fixed : ∀ x,(∀ t : I,F (t,x) = x) → (∀ t : I,G (t,x) = x) →∀ t : I,homotopy (t,x) = x
  concatenation : ∀ q,homotopy q =
    if h : (q.1:ℝ) ≤ 1/2 then
      F (⟨2*q.1,(unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨q.1.property.1,h⟩⟩,q.2)
    else G (⟨2*q.1-1,unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le,q.1.property.2⟩⟩,q.2)

/-- Genuine Mathlib unit-interval concatenation, with the actual join checked. -/
theorem join_unit_flows {Y : Type*} [TopologicalSpace Y] (F G : I × Y → Y)
    (hF : Continuous F) (hG : Continuous G) (hJoin : ∀ x,G (0,x) = F (1,x)) :
    Nonempty (JoinedUnitFlows F G) := by
  let f0 : C(Y,Y) := ⟨fun x => F (0,x),hF.comp (continuous_const.prodMk continuous_id)⟩
  let f1 : C(Y,Y) := ⟨fun x => F (1,x),hF.comp (continuous_const.prodMk continuous_id)⟩
  let f2 : C(Y,Y) := ⟨fun x => G (1,x),hG.comp (continuous_const.prodMk continuous_id)⟩
  let A : ContinuousMap.Homotopy f0 f1 := {
    toFun := F,continuous_toFun := hF,map_zero_left := fun _ => rfl,map_one_left := fun _ => rfl
  }
  let B : ContinuousMap.Homotopy f1 f2 := {
    toFun := G,continuous_toFun := hG,map_zero_left := hJoin,map_one_left := fun _ => rfl
  }
  let H := A.trans B
  exact ⟨{
    homotopy := H
    joint_continuous := H.continuous
    start := H.map_zero_left
    finish := H.map_one_left
    fixed := by
      intro x hf hg t
      rw [ContinuousMap.Homotopy.trans_apply]
      split_ifs <;> first | exact hf _ | exact hg _
    concatenation := ContinuousMap.Homotopy.trans_apply A B
  }⟩

end Poincare4D.ActualSupportedTwoStageSDR
#print axioms Poincare4D.ActualSupportedTwoStageSDR.join_unit_flows
