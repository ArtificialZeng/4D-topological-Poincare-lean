import ActualQuarterRectangleBoundary
import TargetOuterCutSquare
import PortableRadialNormChange

/-! A concrete square-to-quarter-disk homeomorphism, using the existing global
radial norm-change theorem including its continuity at zero. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualQuarterCylinderCube
open Complex Set Metric Topology
open Poincare4D.ActualQuarterLiftRectangle
open Poincare4D.ActualQuarterCylinderCube.RadialReuse

def QuarterDisk : Set ℂ := {z | ‖z‖ ≤ 8 ∧ 0 ≤ z.re ∧ 0 ≤ z.im}
def linear : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
def core : (ℝ × ℝ) ≃ₜ ℂ := radialHomeomorph linear

theorem linear_apply (x : ℝ × ℝ) : linear x = (x.1 : ℂ) + (x.2 : ℂ) * I :=
  Complex.equivRealProdCLM_symm_apply x

theorem norm_core (x : ℝ × ℝ) : ‖core x‖ = ‖x‖ := norm_radial linear x
theorem norm_core_symm (z : ℂ) : ‖core.symm z‖ = ‖z‖ := norm_radial linear.symm z

theorem core_re (x : ℝ × ℝ) : (core x).re = (‖x‖ / ‖linear x‖) * x.1 := by
  change (radial linear x).re = _
  simp [RadialReuse.radial, linear_apply]

theorem core_im (x : ℝ × ℝ) : (core x).im = (‖x‖ / ‖linear x‖) * x.2 := by
  change (radial linear x).im = _
  simp [RadialReuse.radial, linear_apply]

theorem core_symm_fst (z : ℂ) : (core.symm z).1 = (‖z‖ / ‖linear.symm z‖) * z.re := rfl
theorem core_symm_snd (z : ℂ) : (core.symm z).2 = (‖z‖ / ‖linear.symm z‖) * z.im := rfl

theorem core_re_zero_iff (x : ℝ × ℝ) : (core x).re = 0 ↔ x.1 = 0 := by
  by_cases hx : x = 0
  · subst x
    change (RadialReuse.radial linear (0 : ℝ × ℝ)).re = 0 ↔ (0 : ℝ) = 0
    rw [RadialReuse.radial_zero]; simp
  have hc : 0 < ‖x‖ / ‖linear x‖ :=
    div_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr (linear.map_ne_zero_iff.mpr hx))
  rw [core_re, mul_eq_zero, or_iff_right hc.ne']

theorem core_im_zero_iff (x : ℝ × ℝ) : (core x).im = 0 ↔ x.2 = 0 := by
  by_cases hx : x = 0
  · subst x
    change (RadialReuse.radial linear (0 : ℝ × ℝ)).im = 0 ↔ (0 : ℝ) = 0
    rw [RadialReuse.radial_zero]; simp
  have hc : 0 < ‖x‖ / ‖linear x‖ :=
    div_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr (linear.map_ne_zero_iff.mpr hx))
  rw [core_im, mul_eq_zero, or_iff_right hc.ne']

def diskPoint (x : ℝ × ℝ) : ℂ := (8 : ℝ) • core x

theorem diskPoint_norm (x : ℝ × ℝ) : ‖diskPoint x‖ = 8 * ‖x‖ := by
  rw [diskPoint, norm_smul, norm_core]
  norm_num

theorem diskPoint_re (x : ℝ × ℝ) : (diskPoint x).re = 8 * (core x).re := by simp [diskPoint]
theorem diskPoint_im (x : ℝ × ℝ) : (diskPoint x).im = 8 * (core x).im := by simp [diskPoint]

theorem square_pair_norm (q : Square) : ‖(q.1.val, q.2.val)‖ = max q.1.val q.2.val := by
  simp [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg q.1.property.1, abs_of_nonneg q.2.property.1]

def diskMap : C(Square, QuarterDisk) where
  toFun q := ⟨diskPoint (q.1.val, q.2.val), by
    refine ⟨?_, ?_, ?_⟩
    · rw [diskPoint_norm, square_pair_norm]
      have h := max_le q.1.property.2 q.2.property.2
      linarith
    · rw [diskPoint_re, core_re]
      exact mul_nonneg (by norm_num) (mul_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) q.1.property.1)
    · rw [diskPoint_im, core_im]
      exact mul_nonneg (by norm_num) (mul_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) q.2.property.1)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold diskPoint
    exact (core.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).const_smul (8 : ℝ)

theorem diskMap_injective : Function.Injective diskMap := by
  intro p q h
  have he := congrArg Subtype.val h
  change (8 : ℝ) • core (p.1.val, p.2.val) = (8 : ℝ) • core (q.1.val, q.2.val) at he
  have hc := congrArg (fun z : ℂ => (1 / 8 : ℝ) • z) he
  simp only [smul_smul] at hc
  norm_num at hc
  exact Prod.ext (Subtype.ext hc.1) (Subtype.ext hc.2)

theorem diskMap_surjective : Function.Surjective diskMap := by
  intro z
  let w : ℂ := (1 / 8 : ℝ) • z.val
  let x : ℝ × ℝ := core.symm w
  have hwr : 0 ≤ w.re := by
    simpa [w] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) z.property.2.1
  have hwi : 0 ≤ w.im := by
    simpa [w] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) z.property.2.2
  have hx₀ : 0 ≤ x.1 := by
    dsimp [x]; rw [core_symm_fst]
    exact mul_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) hwr
  have hy₀ : 0 ≤ x.2 := by
    dsimp [x]; rw [core_symm_snd]
    exact mul_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) hwi
  have hn : ‖x‖ ≤ 1 := by
    dsimp [x]; rw [norm_core_symm]
    change ‖(1 / 8 : ℝ) • z.val‖ ≤ 1
    rw [norm_smul]
    norm_num
    linarith [z.property.1]
  have hm : max x.1 x.2 ≤ 1 := by
    simpa only [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg hx₀, abs_of_nonneg hy₀] using hn
  let q : Square := (⟨x.1, hx₀, (le_max_left _ _).trans hm⟩,
    ⟨x.2, hy₀, (le_max_right _ _).trans hm⟩)
  refine ⟨q, ?_⟩
  apply Subtype.ext
  change (8 : ℝ) • core (core.symm w) = z.val
  rw [core.apply_symm_apply]
  change (8 : ℝ) • ((1 / 8 : ℝ) • z.val) = z.val
  rw [smul_smul]
  norm_num

def squareDiskHomeomorph : Square ≃ₜ QuarterDisk := by
  letI : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  exact diskMap.continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective diskMap ⟨diskMap_injective, diskMap_surjective⟩)

theorem squareDiskHomeomorph_val (q : Square) :
    (squareDiskHomeomorph q : ℂ) = diskPoint (q.1.val, q.2.val) := rfl

theorem squareDisk_re_zero (q : Square) :
    (squareDiskHomeomorph q : ℂ).re = 0 ↔ q.1.val = 0 := by
  rw [squareDiskHomeomorph_val, diskPoint_re, mul_eq_zero]
  simp only [show (8 : ℝ) ≠ 0 by norm_num, false_or, core_re_zero_iff]

theorem squareDisk_im_zero (q : Square) :
    (squareDiskHomeomorph q : ℂ).im = 0 ↔ q.2.val = 0 := by
  rw [squareDiskHomeomorph_val, diskPoint_im, mul_eq_zero]
  simp only [show (8 : ℝ) ≠ 0 by norm_num, false_or, core_im_zero_iff]

theorem squareDisk_outer (q : Square) :
    ‖(squareDiskHomeomorph q : ℂ)‖ = 8 ↔ q.1.val = 1 ∨ q.2.val = 1 := by
  rw [squareDiskHomeomorph_val, diskPoint_norm, square_pair_norm]
  have hh : 8 * max q.1.val q.2.val = 8 ↔ max q.1.val q.2.val = 1 := by constructor <;> intro h <;> linarith
  rw [hh]
  constructor
  · intro h
    rcases le_total q.1.val q.2.val with hu | hu
    · exact Or.inr ((max_eq_right hu).symm.trans h)
    · exact Or.inl ((max_eq_left hu).symm.trans h)
  · rintro (h | h)
    · rw [h]; exact max_eq_left q.2.property.2
    · rw [h]; exact max_eq_right q.1.property.2

end Poincare4D.ActualQuarterCylinderCube
