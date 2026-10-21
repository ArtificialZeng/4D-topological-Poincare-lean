import ActualQuarterFloorImage

/-!
# DS162: three original floor corner markings

The literal quarter-lift `quarterLift` and the original quotient map
`quarterMap : C(quarterLift, torSurf)` come from the compiled quadrant seed; the
homeomorphism `quarterLiftHomeomorph` and the full image theorem are the Codex
`actual_punctured_torus_quarter_image` results.  The floor surface `floorSurf c`
and its chart homeomorphism `floorSurfHomeo c : floorSurf c ≃ₜ torSurf` are the
original objects of `ActualBoundaryPsi.TorusCore`.

This file supplies the three original floor inverse values required by the
marked-boundary rectification: they are the endpoints of the three distinct
central-axis edges of the actual quarter, namely the left corner on the floor
page and the inner/outer band corners.

No homeomorphism or image of `quarterMap` is assumed here and no new geometric
premise is introduced.  Only the original charts are inverted.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualQuarterCornerMarkings

open Complex Set Metric Topology
open Poincare4D.ActualPuncturedTorusQuadrant
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.BingShrinking.Whitehead

/-- **Left floor corner.**  A quarter-lift point at `-I/2` is the original
floor page point `(thF', 0)`; its inverse floor chart value is exactly
`(thF', 0)`. -/
theorem floor_corner_left (s : Bool) (w : quarterLift)
    (h : (w : ℂ) = -(1 / 2 : ℂ) * I) :
    (((floorSurfHomeo (xor s true)).symm (quarterMap w) : floorSurf (xor s true)) :
        ℝ × ℂ) = (thF', 0) := by
  have hq0 : (0 : ℂ) ∈ floorQ false false := by
    change (0 : ℂ) ∈ floorPage ∧ 0 ≤ sgn false * (0 : ℂ).re ∧ 0 ≤ sgn false * (0 : ℂ).im
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · norm_num
    · rw [show (0 : ℂ) - 1 = ((-1 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    · rw [show (0 : ℂ) + 1 = ((1 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    · simp [sgn]
    · simp [sgn]
  have hqlift : quadLift (0 : ℂ) = -(1 / 2 : ℂ) * I := by
    have hc1 := quadLift_c1 (x := (0 : ℝ)) (by norm_num) (by norm_num)
    have hre : (quadLift (0 : ℂ)).re = 0 := by
      rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by norm_num, hc1.1]
      norm_num [c1X]
    have him : (quadLift (0 : ℂ)).im = -(1 / 2) := by
      rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by norm_num]
      exact hc1.2
    apply Complex.ext
    · simpa using hre
    · rw [him]; norm_num
  let x : ℝ × ℂ := (thF', (0 : ℂ))
  have hxpage : x ∈ pagePart := ⟨rfl, hq0.1⟩
  have hxsurf : x ∈ floorSurf (xor s true) := Or.inl hxpage
  have hchart : (floorSurfHomeo (xor s true)) ⟨x, hxsurf⟩ = quarterMap w := by
    apply Subtype.ext
    rw [floorSurfHomeo_apply]
    change surfChart (xor s true) x = π (w : ℂ)
    rw [surfChart_page hxpage]
    change floorChart (0 : ℂ) = π (w : ℂ)
    rw [floorChart_eq hq0]
    simp only [refl_ff]
    rw [hqlift, h]
  have hs : (floorSurfHomeo (xor s true)).symm (quarterMap w) = ⟨x, hxsurf⟩ := by
    calc (floorSurfHomeo (xor s true)).symm (quarterMap w)
        = (floorSurfHomeo (xor s true)).symm
            ((floorSurfHomeo (xor s true)) ⟨x, hxsurf⟩) := by rw [hchart]
      _ = ⟨x, hxsurf⟩ := (floorSurfHomeo (xor s true)).symm_apply_apply _
  rw [hs]

/-- **Inner band corner.**  A quarter-lift point at `1/2 - I/2` is the original
band point `bandPt c (cA, -2)`; its inverse floor chart value is the original
level `2π + θA + (1 - 1/32)/128` with spatial coordinate `0`. -/
theorem floor_corner_inner (s : Bool) (w : quarterLift)
    (h : (w : ℂ) = (1 / 2 : ℂ) - (1 / 2 : ℂ) * I) :
    (((floorSurfHomeo (xor s true)).symm (quarterMap w) : floorSurf (xor s true)) :
        ℝ × ℂ) = (2 * Real.pi + θA + (1 - (1 / 32 : ℝ)) / 128, 0) := by
  have hbconj : bconj (xor s true) ((-2 : ℝ) : ℂ) = ((-2 : ℝ) : ℂ) :=
    bconj_ofReal (xor s true) (-2)
  have hp : (cA, ((-2 : ℝ) : ℂ)) ∈ Bpar := by
    refine ⟨?_, ?_, ?_⟩
    · simpa using cA_mem_Icc.1
    · simpa using cA_mem_Icc.2
    · rw [show (cA, ((-2 : ℝ) : ℂ)).2 = ((-2 : ℝ) : ℂ) from rfl, Complex.norm_real,
          Real.norm_eq_abs]
      norm_num
  have hxsurf : bandPt (xor s true) (cA, ((-2 : ℝ) : ℂ)) ∈ floorSurf (xor s true) :=
    Or.inr ⟨(cA, ((-2 : ℝ) : ℂ)), hp, rfl⟩
  have hchart : (floorSurfHomeo (xor s true))
      ⟨bandPt (xor s true) (cA, ((-2 : ℝ) : ℂ)), hxsurf⟩ = quarterMap w := by
    apply Subtype.ext
    rw [floorSurfHomeo_apply]
    change surfChart (xor s true) (bandPt (xor s true) (cA, ((-2 : ℝ) : ℂ))) = π (w : ℂ)
    rw [surfChart_band (xor s true) hp]
    rw [h]
    rw [bandChart]
    have hre : ((1 / 2 : ℂ) - (1 / 2 : ℂ) * I).re = (1 / 2 : ℝ) := by norm_num
    have him : ((1 / 2 : ℂ) - (1 / 2 : ℂ) * I).im = (-(1 / 2 : ℝ)) := by norm_num
    have hpi : π ((1 / 2 : ℂ) - (1 / 2 : ℂ) * I) =
        (((1 / 2 : ℝ) : AddCircle (1 : ℝ)), ((-(1 / 2 : ℝ)) : AddCircle (1 : ℝ))) := by
      rw [π_apply, hre, him]
      rw [← AddCircle.coe_neg]
    have hang : angCls (((-2 : ℝ) : ℂ)) = ((-(1 / 2 : ℝ)) : AddCircle (1 : ℝ)) := by
      rw [angCls_eq, Complex.arg_ofReal_of_neg (by norm_num : (-2 : ℝ) < 0)]
      congr 1
      field_simp
    rw [hpi]
    apply Prod.ext
    · rw [show bandX (cA, ((-2 : ℝ) : ℂ)).1 = (1 / 2 : ℝ) by simpa using bandX_cA]
    · rw [show bconj (xor s true) (cA, ((-2 : ℝ) : ℂ)).2 = ((-2 : ℝ) : ℂ) by
        simpa using hbconj]
      exact hang
  have hs : (floorSurfHomeo (xor s true)).symm (quarterMap w) =
      ⟨bandPt (xor s true) (cA, ((-2 : ℝ) : ℂ)), hxsurf⟩ := by
    calc (floorSurfHomeo (xor s true)).symm (quarterMap w)
        = (floorSurfHomeo (xor s true)).symm
            ((floorSurfHomeo (xor s true))
              ⟨bandPt (xor s true) (cA, ((-2 : ℝ) : ℂ)), hxsurf⟩) := by rw [hchart]
      _ = ⟨bandPt (xor s true) (cA, ((-2 : ℝ) : ℂ)), hxsurf⟩ :=
          (floorSurfHomeo (xor s true)).symm_apply_apply _
  rw [hs]
  change bandPt (xor s true) (cA, ((-2 : ℝ) : ℂ)) =
    (2 * Real.pi + θA + (1 - (1 / 32 : ℝ)) / 128, 0)
  apply Prod.ext
  · change bandLev (cA, ((-2 : ℝ) : ℂ)) =
      2 * Real.pi + θA + (1 - (1 / 32 : ℝ)) / 128
    unfold bandLev
    rw [ite_eq_right (show ¬ (cA, ((-2 : ℝ) : ℂ)).1 ≤ sW1 from not_le.mpr sW1_lt_cA)]
    rw [ite_eq_left (show (cA, ((-2 : ℝ) : ℂ)).1 ≤ sW2 from cA_lt_sW2.le)]
    change 2 * Real.pi + θA + wtε * ((1 / 4 + wtr * (-2)) * Real.cos (φA cA)) =
      2 * Real.pi + θA + (1 - (1 / 32 : ℝ)) / 128
    rw [φA_cA, Real.cos_zero, mul_one]
    unfold wtε wtr θA
    ring_nf
  · change (bandPt (xor s true) (cA, ((-2 : ℝ) : ℂ))).2 = 0
    rw [bandPt_snd_hookA (xor s true) ((-2 : ℝ) : ℂ) sW1_lt_cA.le cA_lt_sW2.le]
    rw [show bconj (xor s true) ((-2 : ℝ) : ℂ) = ((-2 : ℝ) : ℂ) from hbconj]
    simp [φA_cA]

/-- **Outer band corner.**  A quarter-lift point at `1/2` is the original band
point `bandPt c (cA, 2)`; its inverse floor chart value is the original level
`2π + θA + (1 + 1/32)/128` with spatial coordinate `0`. -/
theorem floor_corner_outer (s : Bool) (w : quarterLift)
    (h : (w : ℂ) = (1 / 2 : ℂ)) :
    (((floorSurfHomeo (xor s true)).symm (quarterMap w) : floorSurf (xor s true)) :
        ℝ × ℂ) = (2 * Real.pi + θA + (1 + (1 / 32 : ℝ)) / 128, 0) := by
  have hbconj : bconj (xor s true) ((2 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) :=
    bconj_ofReal (xor s true) 2
  have hp : (cA, ((2 : ℝ) : ℂ)) ∈ Bpar := by
    refine ⟨?_, ?_, ?_⟩
    · simpa using cA_mem_Icc.1
    · simpa using cA_mem_Icc.2
    · rw [show (cA, ((2 : ℝ) : ℂ)).2 = ((2 : ℝ) : ℂ) from rfl, Complex.norm_real,
          Real.norm_eq_abs]
      norm_num
  have hxsurf : bandPt (xor s true) (cA, ((2 : ℝ) : ℂ)) ∈ floorSurf (xor s true) :=
    Or.inr ⟨(cA, ((2 : ℝ) : ℂ)), hp, rfl⟩
  have hchart : (floorSurfHomeo (xor s true))
      ⟨bandPt (xor s true) (cA, ((2 : ℝ) : ℂ)), hxsurf⟩ = quarterMap w := by
    apply Subtype.ext
    rw [floorSurfHomeo_apply]
    change surfChart (xor s true) (bandPt (xor s true) (cA, ((2 : ℝ) : ℂ))) = π (w : ℂ)
    rw [surfChart_band (xor s true) hp]
    rw [h]
    rw [bandChart]
    have hre : ((1 / 2 : ℂ)).re = (1 / 2 : ℝ) := by norm_num
    have him : ((1 / 2 : ℂ)).im = (0 : ℝ) := by norm_num
    have hpi : π ((1 / 2 : ℂ)) =
        (((1 / 2 : ℝ) : AddCircle (1 : ℝ)), ((0 : ℝ) : AddCircle (1 : ℝ))) := by
      rw [π_apply, hre, him]
    have hang : angCls (((2 : ℝ) : ℂ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [angCls_eq, Complex.arg_ofReal_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      simp
    rw [hpi]
    apply Prod.ext
    · rw [show bandX (cA, ((2 : ℝ) : ℂ)).1 = (1 / 2 : ℝ) by simpa using bandX_cA]
    · rw [show bconj (xor s true) (cA, ((2 : ℝ) : ℂ)).2 = ((2 : ℝ) : ℂ) by
        simpa using hbconj]
      exact hang
  have hs : (floorSurfHomeo (xor s true)).symm (quarterMap w) =
      ⟨bandPt (xor s true) (cA, ((2 : ℝ) : ℂ)), hxsurf⟩ := by
    calc (floorSurfHomeo (xor s true)).symm (quarterMap w)
        = (floorSurfHomeo (xor s true)).symm
            ((floorSurfHomeo (xor s true))
              ⟨bandPt (xor s true) (cA, ((2 : ℝ) : ℂ)), hxsurf⟩) := by rw [hchart]
      _ = ⟨bandPt (xor s true) (cA, ((2 : ℝ) : ℂ)), hxsurf⟩ :=
          (floorSurfHomeo (xor s true)).symm_apply_apply _
  rw [hs]
  change bandPt (xor s true) (cA, ((2 : ℝ) : ℂ)) =
    (2 * Real.pi + θA + (1 + (1 / 32 : ℝ)) / 128, 0)
  apply Prod.ext
  · change bandLev (cA, ((2 : ℝ) : ℂ)) =
      2 * Real.pi + θA + (1 + (1 / 32 : ℝ)) / 128
    unfold bandLev
    rw [ite_eq_right (show ¬ (cA, ((2 : ℝ) : ℂ)).1 ≤ sW1 from not_le.mpr sW1_lt_cA)]
    rw [ite_eq_left (show (cA, ((2 : ℝ) : ℂ)).1 ≤ sW2 from cA_lt_sW2.le)]
    change 2 * Real.pi + θA + wtε * ((1 / 4 + wtr * 2) * Real.cos (φA cA)) =
      2 * Real.pi + θA + (1 + (1 / 32 : ℝ)) / 128
    rw [φA_cA, Real.cos_zero, mul_one]
    unfold wtε wtr θA
    ring_nf
  · change (bandPt (xor s true) (cA, ((2 : ℝ) : ℂ))).2 = 0
    rw [bandPt_snd_hookA (xor s true) ((2 : ℝ) : ℂ) sW1_lt_cA.le cA_lt_sW2.le]
    rw [show bconj (xor s true) ((2 : ℝ) : ℂ) = ((2 : ℝ) : ℂ) from hbconj]
    simp [φA_cA]

end Poincare4D.ActualQuarterCornerMarkings
