import TargetQuarterOuterCylinder
import TargetImaginaryInnerCutProduct

/-! A single boundary value with the original seven marked faces. -/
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

def quarterFloor (s : Bool) : C(quarterLift,ℝ × ℂ) where
  toFun w := ((floorSurfHomeo (xor s true)).symm (quarterMap w) : ℝ × ℂ)
  continuous_toFun := by fun_prop

def quarterCeiling (s : Bool) : C(quarterLift,ℝ × ℂ) where
  toFun w := windowR s ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w)) : ℝ × ℂ)
  continuous_toFun := by
    rw [show (fun w : quarterLift => windowR s
      ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w)) : ℝ × ℂ)) =
      (fun w => mirror (quarterFloor s (quarterSwapHomeomorph w))) by
        funext w; exact quarter_ceiling_eq_mirror_floor s w]
    exact continuous_mirror.comp ((quarterFloor s).continuous.comp quarterSwapHomeomorph.continuous)

def quarterBoundary : Set (quarterLift × unitInterval) :=
  {p | p.2 = 0 ∨ p.2 = 1 ∨ ‖(p.1 : ℂ)‖ = 1/40 ∨ (p.1 : ℂ).re = 0 ∨
    (p.1 : ℂ).im = 0 ∨ (p.1 : ℂ).re = 1/2 ∨ (p.1 : ℂ).im = -(1/2)}

/-- This selector is only asserted continuous on the actual marked boundary. -/
def quarterBoundaryValue (s : Bool) (p : quarterLift × unitInterval) : ℝ × ℂ :=
  if _h0 : p.2 = 0 then quarterFloor s p.1
  else if _h1 : p.2 = 1 then quarterCeiling s p.1
  else if hn : ‖(p.1 : ℂ)‖ = 1/40 then (quarterOuterCylinder s (⟨p.1,hn⟩,p.2)).val
  else if hr : (p.1 : ℂ).re = 0 then (outerCutProduct s (⟨p.1,hr⟩,p.2)).val.val
  else if hi : (p.1 : ℂ).im = 0 then (imaginaryOuterCutProduct s (⟨p.1,hi⟩,p.2)).val.val
  else if hr : (p.1 : ℂ).re = 1/2 then (innerCutProduct s (⟨p.1,hr⟩,p.2)).val
  else if hi : (p.1 : ℂ).im = -(1/2) then (imaginaryInnerCutProduct s (⟨p.1,hi⟩,p.2)).val
  else quarterFloor s p.1

theorem quarterBoundaryValue_floor (s : Bool) (w : quarterLift) :
    quarterBoundaryValue s (w,0) = quarterFloor s w := by simp [quarterBoundaryValue]

theorem quarterBoundaryValue_ceiling (s : Bool) (w : quarterLift) :
    quarterBoundaryValue s (w,1) = quarterCeiling s w := by simp [quarterBoundaryValue]

theorem quarterBoundaryValue_outer (s : Bool) (w : outerLiftArc) (t : unitInterval) :
    quarterBoundaryValue s (w.val,t) = (quarterOuterCylinder s (w,t) : ℝ × ℂ) := by
  by_cases ht0 : t = 0
  · subst t
    rw [quarterBoundaryValue_floor,quarterOuterCylinder_floor]
    rfl
  by_cases ht1 : t = 1
  · subst t
    rw [quarterBoundaryValue_ceiling,quarterOuterCylinder_ceiling]
    rfl
  simp only [quarterBoundaryValue,ht0,ht1,dite_false]
  rw [dite_eq_left (show ‖(w.val : ℂ)‖ = 1/40 from w.property)]

theorem outerLiftArc_re_zero (w : outerLiftArc) (hr : (w.val : ℂ).re = 0) :
    (w.val : ℂ) = -(1/40:ℂ)*I := by
  have hs := nsq (w.val : ℂ)
  rw [w.property,hr] at hs
  have hi : (w.val : ℂ).im = -(1/40:ℝ) := by
    nlinarith [w.val.property.2.2.2.1]
  apply Complex.ext <;> norm_num [hr,hi]

theorem outerLiftArc_im_zero (w : outerLiftArc) (hi : (w.val : ℂ).im = 0) :
    (w.val : ℂ) = (1/40:ℂ) := by
  have hs := nsq (w.val : ℂ)
  rw [w.property,hi] at hs
  have hr : (w.val : ℂ).re = (1/40:ℝ) := by
    nlinarith [w.val.property.1]
  apply Complex.ext <;> norm_num [hr,hi]

theorem quarterBoundaryValue_realOuter (s : Bool) (w : leftLiftEdge) (t : unitInterval) :
    quarterBoundaryValue s (w.val,t) = (outerCutProduct s (w,t)).val.val := by
  by_cases ht0 : t = 0
  · subst t
    rw [quarterBoundaryValue_floor,outerCutProduct_floor]
    rfl
  by_cases ht1 : t = 1
  · subst t
    rw [quarterBoundaryValue_ceiling,outerCutProduct_ceiling]
    rfl
  by_cases hn : ‖(w.val : ℂ)‖ = 1/40
  · have hw := outerLiftArc_re_zero ⟨w.val,hn⟩ w.property
    rw [quarterBoundaryValue_outer s ⟨w.val,hn⟩,quarterOuterCylinder_formula,
      outerCutProduct_outer s w hw,hw]
    norm_num [Complex.inv_re,Complex.inv_im,Complex.normSq_apply]
    ring
  simp only [quarterBoundaryValue,ht0,ht1,dite_false]
  rw [dite_eq_right hn,dite_eq_left (show (w.val : ℂ).re = 0 from w.property)]

theorem quarterBoundaryValue_imagOuter (s : Bool) (w : imagOuterLiftEdge) (t : unitInterval) :
    quarterBoundaryValue s (w.val,t) = (imaginaryOuterCutProduct s (w,t)).val.val := by
  by_cases ht0 : t = 0
  · subst t
    rw [quarterBoundaryValue_floor,imaginaryOuterCutProduct_floor]
    rfl
  by_cases ht1 : t = 1
  · subst t
    rw [quarterBoundaryValue_ceiling,imaginaryOuterCutProduct_ceiling]
    rfl
  by_cases hn : ‖(w.val : ℂ)‖ = 1/40
  · have hw := outerLiftArc_im_zero ⟨w.val,hn⟩ w.property
    rw [quarterBoundaryValue_outer s ⟨w.val,hn⟩,quarterOuterCylinder_formula,
      imaginaryOuterCutProduct_outer s w hw,hw]
    norm_num
  have hr : (w.val : ℂ).re ≠ 0 := by
    intro hr
    have hs := w.val.property.2.2.2.2
    rw [hr,w.property] at hs
    norm_num at hs
  simp only [quarterBoundaryValue,ht0,ht1,dite_false]
  rw [dite_eq_right hn,dite_eq_right hr,
    dite_eq_left (show (w.val : ℂ).im = 0 from w.property)]

theorem quarterBoundaryValue_realInner (s : Bool) (w : innerLiftEdge) (t : unitInterval) :
    quarterBoundaryValue s (w.val,t) = (innerCutProduct s (w,t)).val := by
  by_cases ht0 : t = 0
  · subst t
    rw [quarterBoundaryValue_floor,innerCutProduct_floor]
    rfl
  by_cases ht1 : t = 1
  · subst t
    rw [quarterBoundaryValue_ceiling,innerCutProduct_ceiling]
    rfl
  have hn : ‖(w.val : ℂ)‖ ≠ 1/40 := by
    intro hn
    have ha := Complex.re_le_norm (w.val : ℂ)
    rw [w.property,hn] at ha
    norm_num at ha
  have hr0 : (w.val : ℂ).re ≠ 0 := by rw [w.property]; norm_num
  by_cases hi0 : (w.val : ℂ).im = 0
  · have hw : (w.val : ℂ) = (1/2:ℂ) := by
      apply Complex.ext
      · norm_num
        exact w.property
      · norm_num
        exact hi0
    rw [quarterBoundaryValue_imagOuter s ⟨w.val,hi0⟩,
      imaginaryOuterCutProduct_central s _ hw,innerCutProduct_centralRight s w hw]
  simp only [quarterBoundaryValue,ht0,ht1,dite_false]
  rw [dite_eq_right hn,dite_eq_right hr0,dite_eq_right hi0,
    dite_eq_left (show (w.val : ℂ).re = 1/2 from w.property)]

theorem quarterBoundaryValue_imagInner (s : Bool) (w : imagInnerLiftEdge) (t : unitInterval) :
    quarterBoundaryValue s (w.val,t) = (imaginaryInnerCutProduct s (w,t)).val := by
  by_cases ht0 : t = 0
  · subst t
    rw [quarterBoundaryValue_floor,imaginaryInnerCutProduct_floor]
    rfl
  by_cases ht1 : t = 1
  · subst t
    rw [quarterBoundaryValue_ceiling,imaginaryInnerCutProduct_ceiling]
    rfl
  have hn : ‖(w.val : ℂ)‖ ≠ 1/40 := by
    intro hn
    have ha := Complex.abs_im_le_norm (w.val : ℂ)
    rw [w.property,hn] at ha
    norm_num at ha
  by_cases hr0 : (w.val : ℂ).re = 0
  · have hw : (w.val : ℂ) = -(1/2:ℂ)*I := by
      apply Complex.ext
      · norm_num
        exact hr0
      · norm_num
        exact w.property
    rw [quarterBoundaryValue_realOuter s ⟨w.val,hr0⟩,
      outerCutProduct_central s _ hw,imaginaryInnerCutProduct_centralLeft s w hw]
  have hi0 : (w.val : ℂ).im ≠ 0 := by rw [w.property]; norm_num
  by_cases hr1 : (w.val : ℂ).re = 1/2
  · have hw : (w.val : ℂ) = (1/2:ℂ)-(1/2:ℂ)*I := by
      apply Complex.ext
      · norm_num
        exact hr1
      · norm_num
        exact w.property
    rw [quarterBoundaryValue_realInner s ⟨w.val,hr1⟩,
      innerCutProduct_centralLeft s _ hw,imaginaryInnerCutProduct_centralRight s w hw]
  simp only [quarterBoundaryValue,ht0,ht1,dite_false]
  rw [dite_eq_right hn,dite_eq_right hr0,dite_eq_right hi0,dite_eq_right hr1,
    dite_eq_left (show (w.val : ℂ).im = -(1/2) from w.property)]

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
