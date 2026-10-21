import TargetImaginaryOuterCutProduct

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Poincare4D.ActualBoundaryPsi.TargetWindowOuterCut
open Poincare4D.ActualPuncturedTorusQuadrant
open Poincare4D.BingShrinking.Whitehead

theorem quarterSwap_imagOuterSource (w : imagOuterLiftEdge) :
    quarterSwapHomeomorph (imagOuterSourceHomeomorph w).val = w.val := by
  apply Subtype.ext
  exact swapLift_involutive (w.val : ℂ)

theorem imaginaryOuterCutProduct_floor (s : Bool) (w : imagOuterLiftEdge) :
    (imaginaryOuterCutProduct s (w,0)).val.val =
      ((floorSurfHomeo (xor s true)).symm (quarterMap w.val) : ℝ × ℂ) := by
  rw [imaginaryOuterCutProduct_formula, unitInterval.symm_zero, outerCutProduct_ceiling,
    quarter_ceiling_eq_mirror_floor, mirror_mirror, quarterSwap_imagOuterSource]

theorem imaginaryOuterCutProduct_ceiling (s : Bool) (w : imagOuterLiftEdge) :
    (imaginaryOuterCutProduct s (w,1)).val.val = windowR s
      ((floorSurfHomeo (xor s true)).symm (rhoSurf s (quarterMap w.val)) : ℝ × ℂ) := by
  rw [imaginaryOuterCutProduct_formula, unitInterval.symm_one, outerCutProduct_floor,
    quarter_ceiling_eq_mirror_floor]
  rfl

theorem imaginaryOuterCutProduct_outer (s : Bool) (w : imagOuterLiftEdge)
    (hw : (w.val : ℂ) = (1/40:ℂ)) (t : unitInterval) :
    (imaginaryOuterCutProduct s (w,t)).val.val = (thF'+t.val/2,(8:ℂ)) := by
  have hs : ((imagOuterSourceHomeomorph w).val : ℂ) = -(1/40:ℂ)*I := by
    change swapLift (w.val : ℂ) = _
    rw [hw]
    apply Complex.ext <;> norm_num [swapLift]
  rw [imaginaryOuterCutProduct_formula, outerCutProduct_outer s _ hs]
  apply Prod.ext
  · dsimp [mirror, thF', unitInterval.symm]
    ring
  · apply Complex.ext <;> norm_num [mirror]

theorem imaginaryOuterCutProduct_central (s : Bool) (w : imagOuterLiftEdge)
    (hw : (w.val : ℂ) = (1/2:ℂ)) (t : unitInterval) :
    (imaginaryOuterCutProduct s (w,t)).val.val = (axisEdge s 2 t : ℝ × ℂ) := by
  have hs : ((imagOuterSourceHomeomorph w).val : ℂ) = -(1/2:ℂ)*I := by
    change swapLift (w.val : ℂ) = _
    rw [hw]
    apply Complex.ext <;> norm_num [swapLift]
  rw [imaginaryOuterCutProduct_formula, outerCutProduct_central s _ hs]
  simpa [cornerSwap] using mirror_axisEdge s 2 t

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
