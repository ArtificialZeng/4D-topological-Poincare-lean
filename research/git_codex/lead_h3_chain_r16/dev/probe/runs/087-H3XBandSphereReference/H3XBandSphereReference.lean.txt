import H3XBandSphere

/-! Actual capped band in four-dimensional coordinates. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped ContinuousMap
namespace Poincare4D.H3X

open Thm51Rows34 Section10Skeleton
abbrev ComplexBandRoom := ℂ × ℝ × ℝ

def cappedBandReference : BeltPatch ComplexBandRoom where
  left := ⟨fun z => (z.val,0,0), by fun_prop⟩
  wall := ⟨fun p => (p.1.val,p.2.val,0), by fun_prop⟩
  right := ⟨fun z => (z.val,1,0), by fun_prop⟩
  left_mark _ := rfl
  right_mark _ := rfl

theorem cappedBandReference_clean : CleanBeltPatch cappedBandReference where
  left_inj _ _ h := Subtype.ext (congrArg (fun p : ComplexBandRoom => p.1) h)
  wall_inj _ _ h := Prod.ext
    (Subtype.ext (congrArg (fun p : ComplexBandRoom => p.1) h))
    (Subtype.ext (congrArg (fun p : ComplexBandRoom => p.2.1) h))
  right_inj _ _ h := Subtype.ext (congrArg (fun p : ComplexBandRoom => p.1) h)
  left_right _ _ h := by
    have e := congrArg (fun p : ComplexBandRoom => p.2.1) h
    change (0:ℝ) = 1 at e
    norm_num at e
  left_wall _ _ _ h := ⟨Subtype.ext (congrArg (fun p : ComplexBandRoom => p.1) h),
    Subtype.ext (congrArg (fun p : ComplexBandRoom => p.2.1) h.symm)⟩
  right_wall _ _ _ h := ⟨Subtype.ext (congrArg (fun p : ComplexBandRoom => p.1) h),
    Subtype.ext (congrArg (fun p : ComplexBandRoom => p.2.1) h.symm)⟩

theorem capped_band_embedded_reference :
    IsClosedEmbedding cappedBandReference.sphere ∧
      range cappedBandReference.sphere =
        range cappedBandReference.left ∪ range cappedBandReference.wall ∪ range cappedBandReference.right :=
  ⟨cappedBandReference.sphere_embedded cappedBandReference_clean, cappedBandReference.sphere_range⟩

#print axioms capped_band_embedded_reference
end Poincare4D.H3X
