import TargetImaginaryOuterCutProduct
import TargetMarkedFaceSeparation

/-! Exact original floor/ceiling exchange by the literal target mirror, and
actual original quotient parameters for both marked end surfaces. No
boundary assembly is imported. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.TargetWindowCutEndPreimages

open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Poincare4D.ActualBoundaryPsi.TargetWindowGrooveFlattening
open Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct
open Poincare4D.ActualPuncturedTorusQuadrant

/-- In the original positive cell, the literal mirror exchanges the whole
original floor surface, including its tube band, with the whole original
ceiling surface. -/
theorem mirror_mem_floor_iff_ceiling (s : Bool) {z : ℝ × ℂ}
    (hz : z ∈ cell s false false) :
    mirror z ∈ floorSurf (xor s true) ↔
      z ∈ windowR s '' floorSurf (xor s true) := by
  have hm := mirror_mem_positive_cell s hz
  rw [full_floor_iff s (xor s true) hm.1, full_ceiling_iff s hz.1]
  have hθ : (mirror z).1 = thF' ↔ z.1 = 2 * Real.pi + 1 / 4 := by
    change 4 * Real.pi - z.1 = thF' ↔ _
    unfold thF'
    constructor <;> intro h <;> linarith
  rw [hθ]
  simp only [aRim, bRim, mirror_im, archARadius_mirror]

/-- The reverse exchange uses the same involutive literal mirror. -/
theorem mirror_mem_ceiling_iff_floor (s : Bool) {z : ℝ × ℂ}
    (hz : z ∈ cell s false false) :
    mirror z ∈ windowR s '' floorSurf (xor s true) ↔
      z ∈ floorSurf (xor s true) := by
  have h := mirror_mem_floor_iff_ceiling s (mirror_mem_positive_cell s hz)
  simpa only [mirror_mirror] using h.symm

/-- Every actual positive-cell floor point has an actual parameter under the
original quotient map and original inverse floor chart. -/
theorem exists_original_floor_parameter (s : Bool) {z : ℝ × ℂ}
    (hz : z ∈ cell s false false) (hf : z ∈ floorSurf (xor s true)) :
    ∃ w : quarterLift,
      ((floorSurfHomeo (xor s true)).symm (quarterMap w) : ℝ × ℂ) = z := by
  let f : floorSurf (xor s true) := ⟨z, hf⟩
  let m : torSurf := floorSurfHomeo (xor s true) f
  have hm : m ∈ floorDomain s false false := by
    change ((floorSurfHomeo (xor s true)).symm m : ℝ × ℂ) ∈ quadrant false false
    dsimp [m]
    rw [Homeomorph.symm_apply_apply]
    exact hz.2
  obtain ⟨v, hv, he⟩ := (mem_floorDomain_iff_exists_quarter_lift s m).mp hm
  let w : quarterLift := ⟨v, hv⟩
  have hw : quarterMap w = m := Subtype.ext he
  refine ⟨w, ?_⟩
  rw [hw]
  dsimp [m]
  rw [Homeomorph.symm_apply_apply]

/-- Every actual positive-cell ceiling point has an actual parameter for
the prescribed ceiling formula, using the original quotient and rho. -/
theorem exists_original_ceiling_parameter (s : Bool) {z : ℝ × ℂ}
    (hz : z ∈ cell s false false)
    (hc : z ∈ windowR s '' floorSurf (xor s true)) :
    ∃ w : quarterLift,
      windowR s ((floorSurfHomeo (xor s true)).symm
        (rhoSurf s (quarterMap w)) : ℝ × ℂ) = z := by
  have hmcell := mirror_mem_positive_cell s hz
  have hmfl := (mirror_mem_floor_iff_ceiling s hz).mpr hc
  obtain ⟨u, hu⟩ := exists_original_floor_parameter s hmcell hmfl
  refine ⟨quarterSwapHomeomorph u, ?_⟩
  rw [quarter_ceiling_eq_mirror_floor]
  have huu : quarterSwapHomeomorph (quarterSwapHomeomorph u) = u := by
    apply Subtype.ext
    exact swapLift_involutive (u : ℂ)
  rw [huu, hu, mirror_mirror]

end Poincare4D.ActualBoundaryPsi.TargetWindowCutEndPreimages
