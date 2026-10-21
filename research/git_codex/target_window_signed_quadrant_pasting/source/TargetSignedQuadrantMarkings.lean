import TargetSignedQuadrantPasting

/-! The pasted global product has exactly the original three markings,
including the unmodified rho in the ceiling and the fixed outer cylinder. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowSignedQuadrantPasting
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct

theorem pastedHomeomorph_floor (s : Bool)
    (H : (floorDomain s false false × unitInterval) ≃ₜ cell s false false)
    (laws : PositiveProductLaws s H) (m : torSurf) :
    (pastedHomeomorph s H laws (m,0)).val =
      ((floorSurfHomeo (xor s true)).symm m : ℝ × ℂ) := by
  obtain ⟨a,b,hm⟩ := quadrant_exists (floorValue s m)
  let p : sourceSlab s (a,b) := ⟨(m,0),hm⟩
  rw [pastedHomeomorph_apply,pastedFunction_branch s H laws (a,b) p,branch_val]
  change physicalReflect a b (H ((positiveSource s (a,b) p).1,0)).val = floorValue s m
  rw [laws.floor]
  change physicalReflect a b (floorValue s (positiveSource s (a,b) p).1.val) = floorValue s m
  rw [positiveSource_floor,physicalReflect_involutive]

theorem pastedHomeomorph_ceiling (s : Bool)
    (H : (floorDomain s false false × unitInterval) ≃ₜ cell s false false)
    (laws : PositiveProductLaws s H) (m : torSurf) :
    (pastedHomeomorph s H laws (m,1)).val = windowR s
      ((floorSurfHomeo (xor s true)).symm (rhoSurf s m) : ℝ × ℂ) := by
  obtain ⟨a,b,hm⟩ := quadrant_exists (floorValue s m)
  let p : sourceSlab s (a,b) := ⟨(m,1),hm⟩
  rw [pastedHomeomorph_apply,pastedFunction_branch s H laws (a,b) p,branch_val]
  change physicalReflect a b (H ((positiveSource s (a,b) p).1,1)).val = _
  rw [laws.ceiling]
  change physicalReflect a b (windowR s ((floorSurfHomeo (xor s true)).symm
    (rhoSurf s (reflectSurf a b m)) : ℝ × ℂ)) = _
  rw [prescribed_ceiling_reflect,physicalReflect_involutive]

theorem pastedHomeomorph_outer (s : Bool)
    (H : (floorDomain s false false × unitInterval) ≃ₜ cell s false false)
    (laws : PositiveProductLaws s H) (f : floorSurf (xor s true))
    (hf : ‖(f : ℝ × ℂ).2‖ = 8) (t : unitInterval) :
    (pastedHomeomorph s H laws (floorSurfHomeo (xor s true) f,t)).val =
      (thF'+(t : ℝ)/2,(f : ℝ × ℂ).2) := by
  let m := floorSurfHomeo (xor s true) f
  have hfm : floorValue s m = (f : ℝ × ℂ) :=
    congrArg Subtype.val ((floorSurfHomeo (xor s true)).symm_apply_apply f)
  obtain ⟨a,b,hm⟩ := quadrant_exists (floorValue s m)
  let p : sourceSlab s (a,b) := ⟨(m,t),hm⟩
  have hn : ‖(floorValue s (positiveSource s (a,b) p).1.val).2‖ = 8 := by
    rw [positiveSource_floor]
    change ‖refl a b (floorValue s m).2‖ = 8
    rw [norm_refl,hfm]
    exact hf
  rw [pastedHomeomorph_apply,pastedFunction_branch s H laws (a,b) p,branch_val]
  change physicalReflect a b (H ((positiveSource s (a,b) p).1,t)).val = _
  rw [laws.outer _ hn]
  change (thF'+(t : ℝ)/2,refl a b (floorValue s (positiveSource s (a,b) p).1.val).2) = _
  rw [positiveSource_floor]
  change (thF'+(t : ℝ)/2,refl a b (refl a b (floorValue s m).2)) = _
  rw [refl_refl,hfm]

/-- Explicitly conditional reduction with exactly the five positive-cell laws.
The actual positive-cell construction discharges this interface in the next module. -/
theorem fullProductExists_of_positiveProductLaws (s : Bool)
    (H : (floorDomain s false false × unitInterval) ≃ₜ cell s false false)
    (laws : PositiveProductLaws s H) : FullProductExists s :=
  ⟨pastedHomeomorph s H laws,pastedHomeomorph_floor s H laws,
    pastedHomeomorph_ceiling s H laws,pastedHomeomorph_outer s H laws⟩

end Poincare4D.ActualBoundaryPsi.TargetWindowSignedQuadrantPasting
