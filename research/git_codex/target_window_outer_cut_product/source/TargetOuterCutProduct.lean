import TargetOuterCutBoundaryBijective
import ActualPuncturedTorusOuterMarking

/-! The actual outer split-cut product. All four boundary arcs are the
original marked curves; no boundary homeomorphism is left as an input. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Poincare4D.ActualPuncturedTorusQuadrant
open Poincare4D.UnitSquareBoundaryExtension
open Poincare4D.BingShrinking.Whitehead

def normalizedOuterProduct (s : Bool) : Square ≃ₜ Square := extend (outerBoundaryHomeomorph s)

theorem normalizedOuterProduct_boundary (s : Bool) (p : boundary) :
    normalizedOuterProduct s p.val=outerPerimeterMap s p := extend_boundary (outerBoundaryHomeomorph s) p

theorem normalizedOuterProduct_floor (s : Bool) (u : unitInterval) :
    normalizedOuterProduct s (u,0)=(0,u) := by
  let p : boundary := ⟨(u,0),Or.inr (Or.inr (Or.inl rfl))⟩
  exact (normalizedOuterProduct_boundary s p).trans (perim_floor s p rfl)

theorem normalizedOuterProduct_ceiling (s : Bool) (u : unitInterval) :
    normalizedOuterProduct s (u,1)=normalizedCeiling s u := by
  let p : boundary := ⟨(u,1),Or.inr (Or.inr (Or.inr rfl))⟩
  exact (normalizedOuterProduct_boundary s p).trans (perim_ceiling s p rfl)

theorem normalizedOuterProduct_outer (s : Bool) (t : unitInterval) :
    normalizedOuterProduct s (1,t)=(t,1) := by
  let p : boundary := ⟨(1,t),Or.inr (Or.inl rfl)⟩
  exact (normalizedOuterProduct_boundary s p).trans (perim_outer s p rfl)

theorem normalizedOuterProduct_central (s : Bool) (t : unitInterval) :
    normalizedOuterProduct s (0,t)=normalizedCentral t := by
  let p : boundary := ⟨(0,t),Or.inl rfl⟩
  exact (normalizedOuterProduct_boundary s p).trans (perim_central s p rfl)

/-- The real outer-cut homeomorphism with all original markings internally constructed. -/
def outerCutProduct (s : Bool) : (leftLiftEdge × unitInterval) ≃ₜ realOuterCut s :=
  ((leftSourceParameter s).prodCongr (Homeomorph.refl unitInterval)).symm.trans
    ((normalizedOuterProduct s).trans (outerCutSquare s))

theorem outerCutProduct_parameter (s : Bool) (u t : unitInterval) :
    outerCutProduct s (leftSourceParameter s u,t)=outerCutSquare s (normalizedOuterProduct s (u,t)) := by
  change outerCutSquare s (normalizedOuterProduct s
    ((leftSourceParameter s).symm (leftSourceParameter s u),t))=_
  rw [Homeomorph.symm_apply_apply]

theorem outerCutProduct_floor (s : Bool) (w : leftLiftEdge) :
    (outerCutProduct s (w,0)).val.val=
      ((floorSurfHomeo (xor s true)).symm (quarterMap w.val) : ℝ × ℂ) := by
  let u := (leftSourceParameter s).symm w
  have hu : leftSourceParameter s u=w := (leftSourceParameter s).apply_symm_apply w
  have he := outerCutProduct_parameter s u 0
  rw [hu,normalizedOuterProduct_floor] at he
  rw [he,outerCutSquare_val,left_floor_value]
  have hh : 8*u.val=(leftFloorHeight s w).val := by rw [← leftSourceParameter_height s u,hu]
  norm_num only [show ((0:unitInterval):ℝ)=0 from rfl,zero_div,add_zero]
  change (thF',(graphHeight thF' u.val : ℂ)*I)=(thF',((leftFloorHeight s w).val : ℂ)*I)
  have hg : graphHeight thF' u.val=(leftFloorHeight s w).val := by
    dsimp [graphHeight]
    rw [outerCutClearance_floor]
    nlinarith [hh]
  rw [hg]

theorem outerCutProduct_ceiling (s : Bool) (w : leftLiftEdge) :
    (outerCutProduct s (w,1)).val.val=windowR s
      ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w.val)) : ℝ × ℂ) := by
  let u := (leftSourceParameter s).symm w
  have hu : leftSourceParameter s u=w := (leftSourceParameter s).apply_symm_apply w
  have he := outerCutProduct_parameter s u 1
  rw [hu,normalizedOuterProduct_ceiling] at he
  rw [he]
  change (outerCutSquare s ((outerCutSquare s).symm
    (leftCeilingArc s (leftSourceParameter s u)))).val.val=_
  rw [Homeomorph.apply_symm_apply,hu]
  rfl

theorem outerCutProduct_central_source (s : Bool) (t : unitInterval) :
    (outerCutProduct s (centralSource,t)).val.val=
      (thF'+t.val*(axisBOuter-thF'),0) := by
  have he := outerCutProduct_parameter s 0 t
  rw [leftSourceParameter_zero,normalizedOuterProduct_central] at he
  rw [he,outerCutSquare_val]
  have hθ : thF'+(centralFraction*t.val)/2=thF'+t.val*(axisBOuter-thF') := by
    unfold centralFraction
    ring
  change (thF'+(centralFraction*t.val)/2,
    (graphHeight (thF'+(centralFraction*t.val)/2) 0 : ℂ)*I)=_
  rw [hθ]
  have hθle : thF'+t.val*(axisBOuter-thF') ≤ axisBOuter := by
    nlinarith [axis_endpoint_order.1,t.property.2]
  have hg := (outerCutClearance_eq_zero_iff _).mpr hθle
  simp [graphHeight,hg]

theorem outerCutProduct_central (s : Bool) (w : leftLiftEdge)
    (hw : (w.val : ℂ)=-(1/2:ℂ)*I) (t : unitInterval) :
    (outerCutProduct s (w,t)).val.val=(axisEdge s 0 t : ℝ × ℂ) := by
  have he : w=centralSource := Subtype.ext (Subtype.ext hw)
  rw [he,outerCutProduct_central_source]
  rfl

theorem outerCutProduct_outer_of_height (s : Bool) (w : leftLiftEdge)
    (hw : (leftFloorHeight s w).val=8) (t : unitInterval) :
    (outerCutProduct s (w,t)).val.val=(thF'+t.val/2,(8:ℂ)*I) := by
  have hw1 : w=leftSourceParameter s 1 := by
    apply (leftFloorHeightHomeomorph s).injective
    apply Subtype.ext
    change (leftFloorHeight s w).val=(leftFloorHeight s (leftSourceParameter s 1)).val
    rw [hw,leftSourceParameter_height]
    norm_num
  rw [hw1,outerCutProduct_parameter,normalizedOuterProduct_outer,outerCutSquare_val]
  simp [graphHeight]

theorem outerCutProduct_outer (s : Bool) (w : leftLiftEdge)
    (hw : (w.val : ℂ)=-(1/40:ℂ)*I) (t : unitInterval) :
    (outerCutProduct s (w,t)).val.val=(thF'+t.val/2,(8:ℂ)*I) := by
  apply outerCutProduct_outer_of_height s w
  change ((floorSurfHomeo (xor s true)).symm (quarterMap w.val) : ℝ × ℂ).2.im=8
  have hn : ‖(w.val : ℂ)‖=(1/40:ℝ) := by rw [hw]; norm_num
  rw [Poincare4D.ActualPuncturedTorusOuterMarking.floor_inv_inner_circle s w.val hn]
  rw [hw]
  norm_num [Complex.inv_im,Complex.normSq_apply]

end Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
