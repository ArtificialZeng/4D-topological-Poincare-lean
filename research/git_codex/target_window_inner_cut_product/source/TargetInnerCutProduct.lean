import TargetInnerCutBoundaryBijective

/-! Actual inner cut product with the original floor, original rho-ceiling,
and both distinct actual central-axis edges. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Poincare4D.ActualPuncturedTorusQuadrant
open Poincare4D.UnitSquareBoundaryExtension
open Poincare4D.BingShrinking.Whitehead

theorem middleClock_physical (u : ℝ) :
    axisBInner+middleClock u*(innerRoof-axisBInner)=axisAInner+u*(axisAOuter-axisAInner) := by
  unfold middleClock lowerFraction upperFraction
  field_simp [innerLeft_gap_pos.ne']
  ring

theorem lowerClock_physical (t : ℝ) :
    axisBInner+(lowerFraction*(1-t))*(innerRoof-axisBInner)=axisAInner+t*(axisBInner-axisAInner) := by
  unfold lowerFraction
  field_simp [innerLeft_gap_pos.ne']
  ring

theorem upperClock_physical (t : ℝ) :
    axisBInner+(upperFraction+t*(1-upperFraction))*(innerRoof-axisBInner)=axisAOuter+t*(innerRoof-axisAOuter) := by
  unfold upperFraction
  field_simp [innerLeft_gap_pos.ne']
  ring

def normalizedInnerProduct (s : Bool) : Square ≃ₜ Square := extend (innerBoundaryHomeomorph s)

theorem normalizedInnerProduct_boundary (s : Bool) (p : boundary) :
    normalizedInnerProduct s p.val=innerPerimeterMap s p := extend_boundary (innerBoundaryHomeomorph s) p

theorem normalizedInnerProduct_floor (s : Bool) (u : unitInterval) :
    normalizedInnerProduct s (u,0)=normalizedInnerFloor u := by
  let p : boundary := ⟨(u,0),Or.inr (Or.inr (Or.inl rfl))⟩
  exact (normalizedInnerProduct_boundary s p).trans (inner_perim_floor s p rfl)

theorem normalizedInnerProduct_ceiling (s : Bool) (u : unitInterval) :
    normalizedInnerProduct s (u,1)=normalizedInnerCeiling s u := by
  let p : boundary := ⟨(u,1),Or.inr (Or.inr (Or.inr rfl))⟩
  exact (normalizedInnerProduct_boundary s p).trans (inner_perim_ceiling s p rfl)

theorem normalizedInnerProduct_lower (s : Bool) (t : unitInterval) :
    normalizedInnerProduct s (0,t)=normalizedLowerCentral t := by
  let p : boundary := ⟨(0,t),Or.inl rfl⟩
  exact (normalizedInnerProduct_boundary s p).trans (inner_perim_lower s p rfl)

theorem normalizedInnerProduct_upper (s : Bool) (t : unitInterval) :
    normalizedInnerProduct s (1,t)=normalizedUpperCentral t := by
  let p : boundary := ⟨(1,t),Or.inr (Or.inl rfl)⟩
  exact (normalizedInnerProduct_boundary s p).trans (inner_perim_upper s p rfl)

/-- The required real inner-cut product; only the original Boolean side is an input. -/
def innerCutProduct (s : Bool) : (innerLiftEdge × unitInterval) ≃ₜ realInnerCut s :=
  ((innerSourceParameter s).prodCongr (Homeomorph.refl unitInterval)).symm.trans
    ((normalizedInnerProduct s).trans (realInnerCutRectangle s))

theorem innerCutProduct_parameter (s : Bool) (u t : unitInterval) :
    innerCutProduct s (innerSourceParameter s u,t)=realInnerCutRectangle s (normalizedInnerProduct s (u,t)) := by
  change realInnerCutRectangle s (normalizedInnerProduct s
    ((innerSourceParameter s).symm (innerSourceParameter s u),t))=_
  rw [Homeomorph.symm_apply_apply]

theorem innerCutProduct_floor (s : Bool) (w : innerLiftEdge) :
    (innerCutProduct s (w,0)).val=
      ((floorSurfHomeo (xor s true)).symm (quarterMap w.val) : ℝ × ℂ) := by
  let u := (innerSourceParameter s).symm w
  have hu : innerSourceParameter s u=w := (innerSourceParameter s).apply_symm_apply w
  have he := innerCutProduct_parameter s u 0
  rw [hu,normalizedInnerProduct_floor] at he
  rw [he]
  apply aPushHomeomorph.injective
  change aPush (realInnerCutRectangle s (normalizedInnerFloor u) : ℝ × ℂ)=
    aPush ((floorSurfHomeo (xor s true)).symm (quarterMap w.val) : ℝ × ℂ)
  rw [rectangle_push,floor_inner_push]
  have hh := innerSourceParameter_height s u
  rw [hu] at hh
  change (innerPoint (normalizedInnerFloor u))=
    (((floorSurfHomeo (xor s true)).symm (quarterMap w.val) : ℝ × ℂ).1,0)
  apply Prod.ext
  · change innerLower (innerRadius*0)+middleClock u.val*(innerRoof-innerLower (innerRadius*0))=_
    rw [mul_zero,innerLower_zero,middleClock_physical]
    exact hh.symm
  · simp [innerPoint,normalizedInnerFloor]

theorem innerCutProduct_ceiling (s : Bool) (w : innerLiftEdge) :
    (innerCutProduct s (w,1)).val=windowR s
      ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w.val)) : ℝ × ℂ) := by
  let u := (innerSourceParameter s).symm w
  have hu : innerSourceParameter s u=w := (innerSourceParameter s).apply_symm_apply w
  have he := innerCutProduct_parameter s u 1
  rw [hu,normalizedInnerProduct_ceiling] at he
  rw [he]
  change (realInnerCutRectangle s ((realInnerCutRectangle s).symm
    (innerCeilingArc s (innerSourceParameter s u)))).val=_
  rw [Homeomorph.apply_symm_apply,hu]
  rfl

theorem innerCutProduct_lower_source (s : Bool) (t : unitInterval) :
    (innerCutProduct s (innerLiftEdgeHomeomorph 0,t)).val=(axisEdge s 1 t : ℝ × ℂ) := by
  have he := innerCutProduct_parameter s 0 t
  rw [innerSourceParameter_zero,normalizedInnerProduct_lower] at he
  rw [he]
  apply aPushHomeomorph.injective
  change aPush (realInnerCutRectangle s (normalizedLowerCentral t) : ℝ × ℂ)=aPush (axisEdge s 1 t : ℝ × ℂ)
  rw [rectangle_push]
  have hx : (axisEdge s 1 t : ℝ × ℂ)=(axisAInner+t.val*(axisBInner-axisAInner),0) := rfl
  rw [hx]
  have hθ : axisAInner+t.val*(axisBInner-axisAInner) ≤ axisAInner := by
    nlinarith [axis_endpoint_order.2.2.1,t.property.1]
  rw [aPush_axis_of_outside (Or.inl hθ)]
  apply Prod.ext
  · change innerLower (innerRadius*0)+(lowerFraction*(1-t.val))*(innerRoof-innerLower (innerRadius*0))=_
    rw [mul_zero,innerLower_zero,lowerClock_physical]
  · simp [innerPoint,normalizedLowerCentral]

theorem innerCutProduct_upper_source (s : Bool) (t : unitInterval) :
    (innerCutProduct s (innerLiftEdgeHomeomorph 1,t)).val=(axisEdge s 2 t : ℝ × ℂ) := by
  have he := innerCutProduct_parameter s 1 t
  rw [innerSourceParameter_one,normalizedInnerProduct_upper] at he
  rw [he]
  apply aPushHomeomorph.injective
  change aPush (realInnerCutRectangle s (normalizedUpperCentral t) : ℝ × ℂ)=aPush (axisEdge s 2 t : ℝ × ℂ)
  rw [rectangle_push]
  have hx : (axisEdge s 2 t : ℝ × ℂ)=(axisAOuter+t.val*(innerRoof-axisAOuter),0) := rfl
  rw [hx]
  have hθ : axisAOuter ≤ axisAOuter+t.val*(innerRoof-axisAOuter) := by
    have hroof : axisAOuter < innerRoof := axis_endpoint_order.2.2.2.2
    nlinarith [t.property.1]
  rw [aPush_axis_of_outside (Or.inr hθ)]
  apply Prod.ext
  · change innerLower (innerRadius*0)+(upperFraction+t.val*(1-upperFraction))*(innerRoof-innerLower (innerRadius*0))=_
    rw [mul_zero,innerLower_zero,upperClock_physical]
  · simp [innerPoint,normalizedUpperCentral]

theorem innerCutProduct_centralLeft (s : Bool) (w : innerLiftEdge)
    (hw : (w.val : ℂ)=(1/2:ℂ)-(1/2:ℂ)*I) (t : unitInterval) :
    (innerCutProduct s (w,t)).val=(axisEdge s 1 t : ℝ × ℂ) := by
  have he : w=innerLiftEdgeHomeomorph 0 := by
    apply Subtype.ext
    apply Subtype.ext
    rw [hw]
    simp [innerLiftEdgeHomeomorph,innerLiftPoint,sub_eq_add_neg]
  rw [he,innerCutProduct_lower_source]

theorem innerCutProduct_centralRight (s : Bool) (w : innerLiftEdge)
    (hw : (w.val : ℂ)=(1/2:ℂ)) (t : unitInterval) :
    (innerCutProduct s (w,t)).val=(axisEdge s 2 t : ℝ × ℂ) := by
  have he : w=innerLiftEdgeHomeomorph 1 := by
    apply Subtype.ext
    apply Subtype.ext
    rw [hw]
    simp [innerLiftEdgeHomeomorph,innerLiftPoint]
  rw [he,innerCutProduct_upper_source]

end Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut
