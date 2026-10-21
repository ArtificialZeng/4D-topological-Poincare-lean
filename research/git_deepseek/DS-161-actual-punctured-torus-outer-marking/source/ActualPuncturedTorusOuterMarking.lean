import ActualPuncturedTorusQuadrantSeed

/-!
# DS161: the original outer-floor marking of the actual inner circle

The literal quarter-lift `quarterLift` and its actual quotient map
`quarterMap : C(quarterLift, torSurf)` come from the compiled seed
`ActualPuncturedTorusQuadrantSeed`.  The floor surface `floorSurf c` and its
chart homeomorphism `floorSurfHomeo c : floorSurf c ≃ₜ torSurf` are the
original objects of `ActualBoundaryPsi.TorusCore`.

This file identifies the image of the inner circle `‖w‖ = 1/40` of the actual
punctured torus under the inverse floor chart with the original outer-floor
page point `(thF', (5 w)⁻¹)`.  It is the marked-face input for the product
existence consumer: the actual inner circle is the original outer floor
circle, not an arbitrary new circle.

No homeomorphism or image of `quarterMap` is asserted here, and no
`FullProductExists`, `fullQuarterHomeo`, `psi`, or Poincaré statement is used.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualPuncturedTorusOuterMarking

open Complex Set Metric Topology
open Poincare4D.ActualPuncturedTorusQuadrant
open Poincare4D.ActualBoundaryPsi.TorusCore

/-- **The original outer-floor marking of the actual inner circle.**

For either floor-surface side `c = xor s true`, the inverse floor chart sends
the actual quotient point `quarterMap w` of an inner-circle point
`‖w‖ = 1/40` to the original outer-floor page point `(thF', (5 w)⁻¹)`.

This is exactly `ringChart`'s outer-ring formula `q ↦ π (1/(5q))` with
`q = (5 w)⁻¹`, hence `1/(5q) = w`: the actual inner circle is the original
outer floor circle. -/
theorem floor_inv_inner_circle (s : Bool) (w : quarterLift)
    (hw : ‖w.val‖ = (1 / 40 : ℝ)) :
    (((floorSurfHomeo (xor s true)).symm (quarterMap w) : floorSurf (xor s true)) :
        ℝ × ℂ) = (thF', (5 * w.val)⁻¹) := by
  set q : ℂ := (5 * w.val)⁻¹ with hq
  have hw0 : w.val ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw
    norm_num at hw
  have hqnorm : ‖q‖ = 8 := by
    rw [hq, norm_inv, norm_mul, hw]
    norm_num
  have hqpage : q ∈ floorPage :=
    mem_floorPage_of_ring (by rw [hqnorm]; norm_num) (by rw [hqnorm])
  let x : ℝ × ℂ := (thF', q)
  have hxpage : x ∈ pagePart := ⟨rfl, hqpage⟩
  have hxsurf : x ∈ floorSurf (xor s true) := Or.inl hxpage
  have hlift : ringLift q = w.val := by
    rw [ringLift, hq]
    field_simp
  have hchart : (floorSurfHomeo (xor s true)) ⟨x, hxsurf⟩ = quarterMap w := by
    apply Subtype.ext
    rw [floorSurfHomeo_apply]
    change surfChart (xor s true) x = (quarterMap w).val
    rw [surfChart_page hxpage]
    change floorChart q = (quarterMap w).val
    rw [floorChart_ring (by rw [hqnorm]; norm_num) (by rw [hqnorm])]
    rw [ringChart, quarterMap_val, hlift]
  have hs : (floorSurfHomeo (xor s true)).symm (quarterMap w) = ⟨x, hxsurf⟩ := by
    calc (floorSurfHomeo (xor s true)).symm (quarterMap w)
        = (floorSurfHomeo (xor s true)).symm
            ((floorSurfHomeo (xor s true)) ⟨x, hxsurf⟩) := by rw [hchart]
      _ = ⟨x, hxsurf⟩ := (floorSurfHomeo (xor s true)).symm_apply_apply _
  rw [hs]

/-- The spatial coordinate of the inverse floor chart image lies on the
original outer circle `‖q‖ = 8`: the actual inner circle `‖w‖ = 1/40` maps to
the outer floor circle under `q = (5 w)⁻¹`. -/
theorem floor_inv_inner_circle_norm8 (s : Bool) (w : quarterLift)
    (hw : ‖w.val‖ = (1 / 40 : ℝ)) :
    ‖(((floorSurfHomeo (xor s true)).symm (quarterMap w) : floorSurf (xor s true)) :
        ℝ × ℂ).2‖ = 8 := by
  rw [floor_inv_inner_circle s w hw, norm_inv, norm_mul, hw]
  norm_num

end Poincare4D.ActualPuncturedTorusOuterMarking
