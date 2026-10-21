import TargetQuarterBoundaryValue

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
open Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut
open Poincare4D.ActualPuncturedTorusQuadrant
open Poincare4D.BingShrinking.Whitehead

theorem exists_axisEdge_zero (s : Bool) {θ : ℝ} (hθ : θ ∈ Icc thF' axisBOuter) :
    ∃ t : unitInterval, (axisEdge s 0 t : ℝ × ℂ) = (θ,0) := by
  let f : unitInterval → ℝ := fun t => (axisEdge s 0 t : ℝ × ℂ).1
  have hc : Continuous f := continuous_fst.comp (continuous_subtype_val.comp (axisEdge s 0).continuous)
  have h0 : f 0 = thF' := by simp [f,axisEdge,axisClock,axisStart]
  have h1 : f 1 = axisBOuter := by simp [f,axisEdge,axisClock,axisFinish]
  obtain ⟨t,ht⟩ := intermediate_value_univ (0:unitInterval) (1:unitInterval) hc
    (show θ ∈ Icc (f 0) (f 1) by rw [h0,h1]; exact hθ)
  exact ⟨t,Prod.ext ht rfl⟩

theorem exists_axisEdge_one (s : Bool) {θ : ℝ} (hθ : θ ∈ Icc axisBInner axisAInner) :
    ∃ t : unitInterval, (axisEdge s 1 t : ℝ × ℂ) = (θ,0) := by
  let f : unitInterval → ℝ := fun t => (axisEdge s 1 t : ℝ × ℂ).1
  have hc : Continuous f := continuous_fst.comp (continuous_subtype_val.comp (axisEdge s 1).continuous)
  have h0 : f 0 = axisAInner := by simp [f,axisEdge,axisClock,axisStart]
  have h1 : f 1 = axisBInner := by simp [f,axisEdge,axisClock,axisFinish]
  obtain ⟨t,ht⟩ := intermediate_value_univ (1:unitInterval) (0:unitInterval) hc
    (show θ ∈ Icc (f 1) (f 0) by rw [h0,h1]; exact hθ)
  exact ⟨t,Prod.ext ht rfl⟩

theorem exists_axisEdge_two (s : Bool) {θ : ℝ} (hθ : θ ∈ Icc axisAOuter (2*Real.pi+1/4)) :
    ∃ t : unitInterval, (axisEdge s 2 t : ℝ × ℂ) = (θ,0) := by
  let f : unitInterval → ℝ := fun t => (axisEdge s 2 t : ℝ × ℂ).1
  have hc : Continuous f := continuous_fst.comp (continuous_subtype_val.comp (axisEdge s 2).continuous)
  have h0 : f 0 = axisAOuter := by simp [f,axisEdge,axisClock,axisStart]
  have h1 : f 1 = 2*Real.pi+1/4 := by simp [f,axisEdge,axisClock,axisFinish]
  obtain ⟨t,ht⟩ := intermediate_value_univ (0:unitInterval) (1:unitInterval) hc
    (show θ ∈ Icc (f 0) (f 1) by rw [h0,h1]; exact hθ)
  exact ⟨t,Prod.ext ht rfl⟩

theorem outerCutProduct_axis_iff (s : Bool) (w : leftLiftEdge) (t : unitInterval) :
    (outerCutProduct s (w,t)).val.val.2.im = 0 ↔ (w.val : ℂ) = -(1/2:ℂ)*I := by
  constructor
  · intro hi
    let z := outerCutProduct s (w,t)
    have hq : z.val.val.2 = 0 := Complex.ext z.property.1 hi
    have hr : 1+grooveRadius ≤ max (128*((2*Real.pi+θB)-z.val.val.1)) 0 := by
      have h := z.property.2
      simpa only [archBRadius,hq,Complex.zero_im,zero_pow (by norm_num : 2 ≠ 0),zero_add,
        Real.sqrt_sq (le_max_right _ _)] using h
    have hθhi : z.val.val.1 ≤ axisBOuter := by
      rcases le_max_iff.mp hr with h | h
      · unfold axisBOuter
        linarith
      · norm_num [grooveRadius] at h
    obtain ⟨u,hu⟩ := exists_axisEdge_zero s ⟨z.val.property.1.1.1,hθhi⟩
    have hz : z.val.val = (z.val.val.1,0) := Prod.ext rfl hq
    have hcentral : (outerCutProduct s (centralSource,u)).val.val = (axisEdge s 0 u : ℝ × ℂ) := by
      apply outerCutProduct_central s centralSource
      rfl
    have he : outerCutProduct s (w,t) = outerCutProduct s (centralSource,u) :=
      Subtype.ext (Subtype.ext (hz.trans (hu.symm.trans hcentral.symm)))
    have hw := congrArg Prod.fst ((outerCutProduct s).injective he)
    change w = centralSource at hw
    rw [hw]
    rfl
  · intro hw
    rw [outerCutProduct_central s w hw]
    rfl

theorem innerCutProduct_axis_iff (s : Bool) (w : innerLiftEdge) (t : unitInterval) :
    (innerCutProduct s (w,t)).val.2.im = 0 ↔
      (w.val : ℂ) = (1/2:ℂ)-(1/2:ℂ)*I ∨ (w.val : ℂ) = (1/2:ℂ) := by
  constructor
  · intro hi
    let z := innerCutProduct s (w,t)
    have hq : z.val.2 = 0 := Complex.ext z.property.2.1 hi
    have hr : max (128*((2*Real.pi+θB)-z.val.1)) 0 ≤ 1-grooveRadius := by
      have h := z.property.2.2
      simpa only [archBRadius,hq,Complex.zero_im,zero_pow (by norm_num : 2 ≠ 0),zero_add,
        Real.sqrt_sq (le_max_right _ _)] using h
    have hθlo : axisBInner ≤ z.val.1 := by
      have h := (le_max_left (128*((2*Real.pi+θB)-z.val.1)) 0).trans hr
      unfold axisBInner
      linarith
    have hza : (z.val.1,(0:ℂ)) ∈ targetWindowCoord s := by
      have h := z.property.1.1
      have he : z.val = (z.val.1,0) := Prod.ext rfl hq
      rw [he] at h
      exact h
    rcases (targetWindowCoord_axis_iff s z.val.1).mp hza with h0 | h1 | h2
    · exfalso
      linarith [axis_endpoint_order.2.1,h0.2]
    · obtain ⟨u,hu⟩ := exists_axisEdge_one s h1
      have hz : z.val = (z.val.1,0) := Prod.ext rfl hq
      have hc := innerCutProduct_lower_source s u
      have he : innerCutProduct s (w,t) = innerCutProduct s (innerLiftEdgeHomeomorph 0,u) :=
        Subtype.ext (hz.trans (hu.symm.trans hc.symm))
      have hw := congrArg Prod.fst ((innerCutProduct s).injective he)
      change w = innerLiftEdgeHomeomorph 0 at hw
      left
      rw [hw]
      norm_num [innerLiftEdgeHomeomorph,innerLiftPoint]
      ring
    · obtain ⟨u,hu⟩ := exists_axisEdge_two s h2
      have hz : z.val = (z.val.1,0) := Prod.ext rfl hq
      have hc := innerCutProduct_upper_source s u
      have he : innerCutProduct s (w,t) = innerCutProduct s (innerLiftEdgeHomeomorph 1,u) :=
        Subtype.ext (hz.trans (hu.symm.trans hc.symm))
      have hw := congrArg Prod.fst ((innerCutProduct s).injective he)
      change w = innerLiftEdgeHomeomorph 1 at hw
      right
      rw [hw]
      norm_num [innerLiftEdgeHomeomorph,innerLiftPoint]
  · rintro (hw | hw)
    · rw [innerCutProduct_centralLeft s w hw]
      rfl
    · rw [innerCutProduct_centralRight s w hw]
      rfl

theorem swapLift_eq_iff (z v : ℂ) : swapLift z = v ↔ z = swapLift v := by
  constructor
  · intro h
    rw [← h,swapLift_involutive]
  · intro h
    rw [h,swapLift_involutive]

theorem imaginaryOuterCutProduct_axis_iff (s : Bool) (w : imagOuterLiftEdge) (t : unitInterval) :
    (imaginaryOuterCutProduct s (w,t)).val.val.2.re = 0 ↔ (w.val : ℂ) = (1/2:ℂ) := by
  change (mirror (outerCutProduct s (imagOuterSourceHomeomorph w,unitInterval.symm t)).val.val).2.re = 0 ↔ _
  rw [mirror_re,outerCutProduct_axis_iff]
  change swapLift (w.val : ℂ) = -(1/2:ℂ)*I ↔ _
  rw [swapLift_eq_iff]
  have h : swapLift (-(1/2:ℂ)*I) = (1/2:ℂ) := by
    apply Complex.ext <;> norm_num [swapLift]
  rw [h]

theorem imaginaryInnerCutProduct_axis_iff (s : Bool) (w : imagInnerLiftEdge) (t : unitInterval) :
    (imaginaryInnerCutProduct s (w,t)).val.2.re = 0 ↔
      (w.val : ℂ) = -(1/2:ℂ)*I ∨ (w.val : ℂ) = (1/2:ℂ)-(1/2:ℂ)*I := by
  change (mirror (innerCutProduct s (imagInnerSourceHomeomorph w,unitInterval.symm t)).val).2.re = 0 ↔ _
  rw [mirror_re,innerCutProduct_axis_iff]
  change (swapLift (w.val : ℂ) = (1/2:ℂ)-(1/2:ℂ)*I ∨ swapLift (w.val : ℂ) = (1/2:ℂ)) ↔ _
  rw [swapLift_eq_iff,swapLift_eq_iff]
  have hc : swapLift ((1/2:ℂ)-(1/2:ℂ)*I) = (1/2:ℂ)-(1/2:ℂ)*I := by
    apply Complex.ext <;> norm_num [swapLift]
  have hr : swapLift (1/2:ℂ) = -(1/2:ℂ)*I := by
    apply Complex.ext <;> norm_num [swapLift]
  rw [hc,hr]
  exact or_comm

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
