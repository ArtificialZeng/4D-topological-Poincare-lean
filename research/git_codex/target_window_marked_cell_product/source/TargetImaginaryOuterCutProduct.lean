import TargetOuterCutProduct
import TargetCentralEdgeMarkings

/-! Opposite split cuts are derived from the same outer product, using the
literal source swap, target mirror, and time reversal. -/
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

def imagOuterLiftEdge : Set quarterLift := {w | (w : ℂ).im = 0}

def imagOuterCut (s : Bool) : Set (cell s false false) :=
  {z | z.val.2.im = 0 ∧ 1 + grooveRadius ≤ archARadius z.val}

theorem mirror_mem_positive_cell (s : Bool) {z : ℝ × ℂ}
    (hz : z ∈ cell s false false) : mirror z ∈ cell s false false := by
  refine ⟨mirror_mem_target s hz.1, ?_⟩
  have hq := hz.2
  simpa only [quadrant, Set.mem_ofPred_eq, sgn, Bool.false_eq_true, ite_false,
    one_mul, mirror_re, mirror_im] using And.intro hq.2 hq.1

/-- Actual source-edge swap; no new choice of a face map. -/
def imagOuterSourceHomeomorph : imagOuterLiftEdge ≃ₜ leftLiftEdge where
  toFun w := ⟨quarterSwapHomeomorph w.val, by
    change (swapLift (w.val : ℂ)).re = 0
    rw [swapLift_re, w.property]
    simp⟩
  invFun w := ⟨quarterSwapHomeomorph w.val, by
    change (swapLift (w.val : ℂ)).im = 0
    rw [swapLift_im, w.property]
    simp⟩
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

/-- The target mirror exchanges the two actual outer split-cut components. -/
def mirrorOuterCutHomeomorph (s : Bool) : realOuterCut s ≃ₜ imagOuterCut s where
  toFun z := ⟨⟨mirror z.val.val, mirror_mem_positive_cell s z.val.property⟩, by
    exact ⟨(mirror_im _).trans z.property.1, by
      simpa only [archARadius_mirror] using z.property.2⟩⟩
  invFun z := ⟨⟨mirror z.val.val, mirror_mem_positive_cell s z.val.property⟩, by
    exact ⟨(mirror_re _).trans z.property.1, by
      simpa only [archBRadius_mirror] using z.property.2⟩⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    exact mirror_mirror z.val.val
  right_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    exact mirror_mirror z.val.val
  continuous_toFun := ((continuous_mirror.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_mirror.comp
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _

theorem mirror_axisEdge (s : Bool) (i : Fin 3) (t : unitInterval) :
    mirror (axisEdge s (cornerSwap i) (unitInterval.symm t) : ℝ × ℂ) =
      (axisEdge s i t : ℝ × ℂ) := by
  fin_cases i <;> apply Prod.ext
  all_goals norm_num [axisEdge, axisClock, axisStart, axisFinish, cornerSwap,
    unitInterval.symm, mirror, axisBOuter, axisBInner, axisAInner, axisAOuter,
    θA, θB, grooveRadius, thF']
  all_goals ring

/-- The imaginary outer face uses exactly the already constructed real face. -/
def imaginaryOuterCutProduct (s : Bool) :
    (imagOuterLiftEdge × unitInterval) ≃ₜ imagOuterCut s :=
  (imagOuterSourceHomeomorph.prodCongr unitInterval.symmHomeomorph).trans
    ((outerCutProduct s).trans (mirrorOuterCutHomeomorph s))

theorem imaginaryOuterCutProduct_formula (s : Bool) (w : imagOuterLiftEdge)
    (t : unitInterval) :
    (imaginaryOuterCutProduct s (w,t)).val.val =
      mirror (outerCutProduct s (imagOuterSourceHomeomorph w,unitInterval.symm t)).val.val := rfl

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
