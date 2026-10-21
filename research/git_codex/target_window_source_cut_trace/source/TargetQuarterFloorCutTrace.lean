import TargetSignedMarkingReflection
import ActualPuncturedTorusQuadrantSeed

/-! The actual coordinate cut traces of the original inverse floor chart.
Reflection fixed points are computed on the literal torus quotient; the
half-width/half-height bounds force the lattice translates to be endpoints. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBoundaryPsi.TargetWindowSourceCutTrace
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualPuncturedTorusQuadrant
open Poincare4D.ActualBoundaryPsi.TargetWindowMarkedCellProduct

/-- A fixed physical real reflection is exactly the actual real coordinate cut. -/
theorem physicalReflect_re_fixed_iff (x : ℝ × ℂ) :
    physicalReflect true false x = x ↔ x.2.re = 0 := by
  constructor
  · intro h
    have he := congrArg (fun z : ℝ × ℂ => z.2.re) h
    simp only [physicalReflect, refl_re, sgn, ite_true, neg_one_mul] at he
    linarith
  · intro h
    apply Prod.ext
    · rfl
    · apply Complex.ext
      · simp [physicalReflect, refl_re, sgn, h]
      · simp [physicalReflect, refl_im, sgn]

/-- The analogous physical imaginary reflection. -/
theorem physicalReflect_im_fixed_iff (x : ℝ × ℂ) :
    physicalReflect false true x = x ↔ x.2.im = 0 := by
  constructor
  · intro h
    have he := congrArg (fun z : ℝ × ℂ => z.2.im) h
    simp only [physicalReflect, refl_im, sgn, ite_true, neg_one_mul] at he
    linarith
  · intro h
    apply Prod.ext
    · rfl
    · apply Complex.ext
      · simp [physicalReflect, refl_re, sgn]
      · simp [physicalReflect, refl_im, sgn, h]

/-- The genuine inverse floor chart conjugates the original reflections. -/
theorem inverse_floor_reflection_fixed_iff (c a b : Bool) (m : torSurf) :
    physicalReflect a b ((floorSurfHomeo c).symm m : ℝ × ℂ) =
      ((floorSurfHomeo c).symm m : ℝ × ℂ) ↔ reflectSurf a b m = m := by
  rw [← floorSurfHomeo_symm_reflect]
  constructor
  · intro h
    apply (floorSurfHomeo c).symm.injective
    exact Subtype.ext h
  · intro h
    rw [h]

/-- On the actual quarter lift, the two fixed real circles are its two vertical edges. -/
theorem quarter_pi_real_reflection_iff (w : quarterLift) :
    π (refl true false (w : ℂ)) = π (w : ℂ) ↔
      (w : ℂ).re = 0 ∨ (w : ℂ).re = 1 / 2 := by
  constructor
  · intro h
    obtain ⟨m, n, he⟩ := π_eq_π_iff.mp h
    have hre : -(w : ℂ).re = (w : ℂ).re + (m : ℝ) := by
      have hh := congrArg Complex.re he
      simpa [refl_re, sgn] using hh
    have hmlo : (-1 : ℝ) ≤ (m : ℝ) := by linarith [w.property.2.1]
    have hmhi : (m : ℝ) ≤ 0 := by linarith [w.property.1]
    have hmlo' : (-1 : ℤ) ≤ m := by exact_mod_cast hmlo
    have hmhi' : m ≤ (0 : ℤ) := by exact_mod_cast hmhi
    have hm : m = -1 ∨ m = 0 := by omega
    rcases hm with hm | hm
    · right; rw [hm] at hre; norm_num at hre; linarith
    · left; rw [hm] at hre; norm_num at hre; linarith
  · rintro (h | h)
    · apply π_eq_π_iff.mpr
      refine ⟨0, 0, ?_⟩
      apply Complex.ext <;> norm_num [refl_re, refl_im, sgn, h]
    · apply π_eq_π_iff.mpr
      refine ⟨-1, 0, ?_⟩
      apply Complex.ext <;> norm_num [refl_re, refl_im, sgn, h]

/-- The fixed imaginary circles are exactly the two horizontal edges. -/
theorem quarter_pi_imag_reflection_iff (w : quarterLift) :
    π (refl false true (w : ℂ)) = π (w : ℂ) ↔
      (w : ℂ).im = 0 ∨ (w : ℂ).im = -(1 / 2) := by
  constructor
  · intro h
    obtain ⟨m, n, he⟩ := π_eq_π_iff.mp h
    have him : -(w : ℂ).im = (w : ℂ).im + (n : ℝ) := by
      have hh := congrArg Complex.im he
      simpa [refl_im, sgn] using hh
    have hnlo : (0 : ℝ) ≤ (n : ℝ) := by linarith [w.property.2.2.2.1]
    have hnhi : (n : ℝ) ≤ 1 := by linarith [w.property.2.2.1]
    have hnlo' : (0 : ℤ) ≤ n := by exact_mod_cast hnlo
    have hnhi' : n ≤ (1 : ℤ) := by exact_mod_cast hnhi
    have hn : n = 0 ∨ n = 1 := by omega
    rcases hn with hn | hn
    · left; rw [hn] at him; norm_num at him; linarith
    · right; rw [hn] at him; norm_num at him; linarith
  · rintro (h | h)
    · apply π_eq_π_iff.mpr
      refine ⟨0, 0, ?_⟩
      apply Complex.ext <;> norm_num [refl_re, refl_im, sgn, h]
    · apply π_eq_π_iff.mpr
      refine ⟨0, 1, ?_⟩
      apply Complex.ext <;> norm_num [refl_re, refl_im, sgn, h]

/-- The original inverse floor chart's real cut, with no chart substitution. -/
theorem quarterFloor_real_cut_iff (s : Bool) (w : quarterLift) :
    (((floorSurfHomeo (xor s true)).symm (quarterMap w) : ℝ × ℂ).2.re = 0) ↔
      (w : ℂ).re = 0 ∨ (w : ℂ).re = 1 / 2 := by
  rw [← physicalReflect_re_fixed_iff, inverse_floor_reflection_fixed_iff]
  have he : reflectSurf true false (quarterMap w) = quarterMap w ↔
      π (refl true false (w : ℂ)) = π (w : ℂ) := by
    constructor
    · intro h
      have hh := congrArg Subtype.val h
      simpa only [reflectSurf, quarterMap_val, reflectTor_pi] using hh
    · intro h
      apply Subtype.ext
      change reflectTor true false (π (w : ℂ)) = π (w : ℂ)
      rw [reflectTor_pi]
      exact h
  rw [he, quarter_pi_real_reflection_iff]

/-- The original inverse floor chart's imaginary cut. -/
theorem quarterFloor_imag_cut_iff (s : Bool) (w : quarterLift) :
    (((floorSurfHomeo (xor s true)).symm (quarterMap w) : ℝ × ℂ).2.im = 0) ↔
      (w : ℂ).im = 0 ∨ (w : ℂ).im = -(1 / 2) := by
  rw [← physicalReflect_im_fixed_iff, inverse_floor_reflection_fixed_iff]
  have he : reflectSurf false true (quarterMap w) = quarterMap w ↔
      π (refl false true (w : ℂ)) = π (w : ℂ) := by
    constructor
    · intro h
      have hh := congrArg Subtype.val h
      simpa only [reflectSurf, quarterMap_val, reflectTor_pi] using hh
    · intro h
      apply Subtype.ext
      change reflectTor false true (π (w : ℂ)) = π (w : ℂ)
      rw [reflectTor_pi]
      exact h
  rw [he, quarter_pi_imag_reflection_iff]

end Poincare4D.ActualBoundaryPsi.TargetWindowSourceCutTrace
