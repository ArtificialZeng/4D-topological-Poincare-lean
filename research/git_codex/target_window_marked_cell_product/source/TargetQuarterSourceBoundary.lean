import TargetQuarterBoundaryValue
import ActualCubeBoundaryExtension

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualPuncturedTorusQuadrant
open Poincare4D.ActualQuarterLiftRectangle

/-- The two existing closed interval types, with their literal real clock preserved. -/
def sourceClockHomeomorph : J ≃ₜ unitInterval where
  toFun t := ⟨t.val,t.property⟩
  invFun t := ⟨t.val,t.property⟩
  left_inv _t := rfl
  right_inv _t := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

def sourcePrismHomeomorph : Cube ≃ₜ quarterLift × unitInterval :=
  prismHomeomorph.trans ((Homeomorph.refl quarterLift).prodCongr sourceClockHomeomorph)

theorem prism_mem_quarterBoundary_iff (q : Cube) :
    sourcePrismHomeomorph q ∈ quarterBoundary ↔ q ∈ Poincare4D.ActualCubeBoundaryExtension.boundary := by
  have ht0 : (sourcePrismHomeomorph q).2 = 0 ↔ (sourcePrismHomeomorph q).2.val = 0 := by
    constructor
    · intro h; exact congrArg Subtype.val h
    · intro h
      apply Subtype.ext
      exact h
  have ht1 : (sourcePrismHomeomorph q).2 = 1 ↔ (sourcePrismHomeomorph q).2.val = 1 := by
    constructor
    · intro h; exact congrArg Subtype.val h
    · intro h
      apply Subtype.ext
      exact h
  have he : sourcePrismHomeomorph q ∈ quarterBoundary ↔
      sourceEdge (sourcePrismHomeomorph q).1 ∨ (sourcePrismHomeomorph q).2.val = 0 ∨
        (sourcePrismHomeomorph q).2.val = 1 := by
    change ((sourcePrismHomeomorph q).2 = 0 ∨ (sourcePrismHomeomorph q).2 = 1 ∨
      ‖((sourcePrismHomeomorph q).1 : ℂ)‖ = 1/40 ∨ ((sourcePrismHomeomorph q).1 : ℂ).re = 0 ∨
      ((sourcePrismHomeomorph q).1 : ℂ).im = 0 ∨ ((sourcePrismHomeomorph q).1 : ℂ).re = 1/2 ∨
      ((sourcePrismHomeomorph q).1 : ℂ).im = -(1/2)) ↔ _
    rw [ht0,ht1]
    unfold sourceEdge
    tauto
  apply he.trans
  exact prism_marked_boundary_iff q

def sourceCubeBoundaryHomeomorph :
    Poincare4D.ActualCubeBoundaryExtension.boundary ≃ₜ quarterBoundary where
  toFun q := ⟨sourcePrismHomeomorph q.val,(prism_mem_quarterBoundary_iff q.val).mpr q.property⟩
  invFun p := ⟨sourcePrismHomeomorph.symm p.val,by
    apply (prism_mem_quarterBoundary_iff _).mp
    rw [Homeomorph.apply_symm_apply]
    exact p.property⟩
  left_inv q := Subtype.ext (sourcePrismHomeomorph.symm_apply_apply q.val)
  right_inv p := Subtype.ext (sourcePrismHomeomorph.apply_symm_apply p.val)
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact sourcePrismHomeomorph.continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact sourcePrismHomeomorph.symm.continuous.comp continuous_subtype_val

theorem sourceCubeBoundaryHomeomorph_val (q : Poincare4D.ActualCubeBoundaryExtension.boundary) :
    (sourceCubeBoundaryHomeomorph q).val = sourcePrismHomeomorph q.val := rfl

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
