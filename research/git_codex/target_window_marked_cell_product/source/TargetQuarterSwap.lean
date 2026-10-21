import TargetSignedMarkingReflection
import ActualPuncturedTorusQuadrantSeed

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualPuncturedTorusQuadrant

theorem swapLift_mem_quarterLift_iff (z : ℂ) : swapLift z ∈ quarterLift ↔ z ∈ quarterLift := by
  simp only [quarterLift, Set.mem_ofPred_eq, swapLift_re, swapLift_im, neg_sq]
  constructor <;> intro h <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]

theorem continuous_swapLift : Continuous swapLift := by unfold swapLift; fun_prop

/-- A literal source reflection; it does not replace the unproved floor-image theorem. -/
def quarterSwapHomeomorph : quarterLift ≃ₜ quarterLift where
  toFun z := ⟨swapLift z, (swapLift_mem_quarterLift_iff z).mpr z.property⟩
  invFun z := ⟨swapLift z, (swapLift_mem_quarterLift_iff z).mpr z.property⟩
  left_inv z := by apply Subtype.ext; exact swapLift_involutive z
  right_inv z := by apply Subtype.ext; exact swapLift_involutive z
  continuous_toFun := (continuous_swapLift.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_swapLift.comp continuous_subtype_val).subtype_mk _

theorem quarterMap_swap (z : quarterLift) :
    quarterMap (quarterSwapHomeomorph z) = swapSurf (quarterMap z) := by
  apply Subtype.ext
  exact (swapTor_pi z).symm

/-- The actual quotient image is invariant, without a floor-domain hypothesis. -/
theorem swapSurf_mem_range_quarterMap_iff (m : torSurf) :
    swapSurf m ∈ Set.range quarterMap ↔ m ∈ Set.range quarterMap := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨quarterSwapHomeomorph z, ?_⟩
    rw [quarterMap_swap, hz, swapSurf_involutive]
  · rintro ⟨z, rfl⟩
    exact ⟨quarterSwapHomeomorph z, quarterMap_swap z⟩

end Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
