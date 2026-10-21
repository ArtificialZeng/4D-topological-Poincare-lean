import TargetImaginaryOuterCutMarkings
import TargetInnerCutProduct

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Poincare4D.ActualBoundaryPsi.TargetWindowInnerCut
open Poincare4D.ActualPuncturedTorusQuadrant

def imagInnerLiftEdge : Set quarterLift := {w | (w : ℂ).im = -(1/2)}

def imagInnerCut (s : Bool) : Set (ℝ × ℂ) :=
  {z | z ∈ cell s false false ∧ z.2.im = 0 ∧ archARadius z ≤ 1-grooveRadius}

def imagInnerSourceHomeomorph : imagInnerLiftEdge ≃ₜ innerLiftEdge where
  toFun w := ⟨quarterSwapHomeomorph w.val, by
    change (swapLift (w.val : ℂ)).re = 1/2
    rw [swapLift_re,w.property]
    ring⟩
  invFun w := ⟨quarterSwapHomeomorph w.val, by
    change (swapLift (w.val : ℂ)).im = -(1/2)
    rw [swapLift_im,w.property]⟩
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    exact swapLift_involutive (w.val : ℂ)
  right_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    exact swapLift_involutive (w.val : ℂ)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact quarterSwapHomeomorph.continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact quarterSwapHomeomorph.continuous.comp continuous_subtype_val

def mirrorInnerCutHomeomorph (s : Bool) : realInnerCut s ≃ₜ imagInnerCut s where
  toFun z := ⟨mirror z.val,mirror_mem_positive_cell s z.property.1,by
    exact ⟨(mirror_im _).trans z.property.2.1,by
      simpa only [archARadius_mirror] using z.property.2.2⟩⟩
  invFun z := ⟨mirror z.val,mirror_mem_positive_cell s z.property.1,by
    exact ⟨(mirror_re _).trans z.property.2.1,by
      simpa only [archBRadius_mirror] using z.property.2.2⟩⟩
  left_inv z := Subtype.ext (mirror_mirror z.val)
  right_inv z := Subtype.ext (mirror_mirror z.val)
  continuous_toFun := (continuous_mirror.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_mirror.comp continuous_subtype_val).subtype_mk _

/-- The opposite inner cut is derived from the same ONE actual inner product. -/
def imaginaryInnerCutProduct (s : Bool) :
    (imagInnerLiftEdge × unitInterval) ≃ₜ imagInnerCut s :=
  (imagInnerSourceHomeomorph.prodCongr unitInterval.symmHomeomorph).trans
    ((innerCutProduct s).trans (mirrorInnerCutHomeomorph s))

theorem imaginaryInnerCutProduct_formula (s : Bool) (w : imagInnerLiftEdge) (t : unitInterval) :
    (imaginaryInnerCutProduct s (w,t)).val =
      mirror (innerCutProduct s (imagInnerSourceHomeomorph w,unitInterval.symm t)).val := rfl

theorem quarterSwap_imagInnerSource (w : imagInnerLiftEdge) :
    quarterSwapHomeomorph (imagInnerSourceHomeomorph w).val = w.val := by
  apply Subtype.ext
  exact swapLift_involutive (w.val : ℂ)

theorem imaginaryInnerCutProduct_floor (s : Bool) (w : imagInnerLiftEdge) :
    (imaginaryInnerCutProduct s (w,0)).val =
      ((floorSurfHomeo (xor s true)).symm (quarterMap w.val) : ℝ × ℂ) := by
  rw [imaginaryInnerCutProduct_formula,unitInterval.symm_zero,innerCutProduct_ceiling,
    quarter_ceiling_eq_mirror_floor,mirror_mirror,quarterSwap_imagInnerSource]

theorem imaginaryInnerCutProduct_ceiling (s : Bool) (w : imagInnerLiftEdge) :
    (imaginaryInnerCutProduct s (w,1)).val = windowR s
      ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w.val)) : ℝ × ℂ) := by
  rw [imaginaryInnerCutProduct_formula,unitInterval.symm_one,innerCutProduct_floor,
    quarter_ceiling_eq_mirror_floor]
  rfl

theorem imaginaryInnerCutProduct_centralLeft (s : Bool) (w : imagInnerLiftEdge)
    (hw : (w.val : ℂ) = -(1/2:ℂ)*I) (t : unitInterval) :
    (imaginaryInnerCutProduct s (w,t)).val = (axisEdge s 0 t : ℝ × ℂ) := by
  have hs : ((imagInnerSourceHomeomorph w).val : ℂ) = (1/2:ℂ) := by
    change swapLift (w.val : ℂ) = _
    rw [hw]
    apply Complex.ext <;> norm_num [swapLift]
  rw [imaginaryInnerCutProduct_formula,innerCutProduct_centralRight s _ hs]
  simpa [cornerSwap] using mirror_axisEdge s 0 t

theorem imaginaryInnerCutProduct_centralRight (s : Bool) (w : imagInnerLiftEdge)
    (hw : (w.val : ℂ) = (1/2:ℂ)-(1/2:ℂ)*I) (t : unitInterval) :
    (imaginaryInnerCutProduct s (w,t)).val = (axisEdge s 1 t : ℝ × ℂ) := by
  have hs : ((imagInnerSourceHomeomorph w).val : ℂ) = (1/2:ℂ)-(1/2:ℂ)*I := by
    change swapLift (w.val : ℂ) = _
    rw [hw]
    apply Complex.ext <;> norm_num [swapLift]
  rw [imaginaryInnerCutProduct_formula,innerCutProduct_centralLeft s _ hs]
  simpa [cornerSwap] using mirror_axisEdge s 1 t

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
