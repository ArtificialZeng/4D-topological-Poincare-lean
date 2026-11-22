import RGCConsumers

/-! Coordinate certificates for the wide-cut regression model. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.R10F

open FiniteBranchingPlumbingTower ThreadingContract
open CoreCassonTarget (rootKinks OpenAttachingRegion standardAttachingMap)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)
open IdealHandleModel (Handle protectedCollar)

private abbrev Disk4 := closedBall (0 : ℂ) 4

private theorem norm_scale (R : ℝ) (hR : 0 < R) (z : ℂ) :
    ‖((4 / R : ℝ) : ℂ) * z‖ = (4 * ‖z‖) / R := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos (by norm_num) hR), div_mul_eq_mul_div]

private def scale (R : ℝ) (hR : 0 < R) : ℂ ≃ₜ ℂ :=
  Homeomorph.mulLeft₀ (↑(4 / R : ℝ)) (by exact_mod_cast (div_pos (by norm_num) hR).ne')

private def linearClosed (R : ℝ) (hR : 0 < R) : closedBall (0 : ℂ) R ≃ₜ Disk4 :=
  (scale R hR).subtype fun z => by
    change z ∈ closedBall 0 R ↔ ↑(4 / R : ℝ) * z ∈ closedBall 0 4
    rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_scale R hR, div_le_iff₀ hR]
    constructor <;> intro h <;> linarith

private def linearOpen (R : ℝ) (hR : 0 < R) : ball (0 : ℂ) R ≃ₜ ball (0 : ℂ) 4 :=
  (scale R hR).subtype fun z => by
    change z ∈ ball 0 R ↔ ↑(4 / R : ℝ) * z ∈ ball 0 4
    rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_scale R hR, div_lt_iff₀ hR]
    constructor <;> intro h <;> linarith

private theorem normal_pos : 0 < normalRadius := by
  norm_num [GlobalSelfPlumbing.normalRadius]

private theorem disk_bound (z : Disk4) : ‖z.val‖ ≤ 4 := mem_closedBall_zero_iff.mp z.property

private theorem bump_den (z : Disk4) : 0 < 1 + 7 * ‖z.val‖ / 4 := by
  linarith [norm_nonneg z.val]

private theorem unbump_den (z : Disk4) : 0 < 8 - 7 * ‖z.val‖ / 4 := by
  linarith [disk_bound z]

private def bump (z : Disk4) : ℂ := ↑(8 / (1 + 7 * ‖z.val‖ / 4) : ℝ) * z.val
private def unbump (z : Disk4) : ℂ := ↑(1 / (8 - 7 * ‖z.val‖ / 4) : ℝ) * z.val

private theorem norm_bump (z : Disk4) : ‖bump z‖ = 8 * ‖z.val‖ / (1 + 7 * ‖z.val‖ / 4) := by
  rw [bump, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos (by norm_num) (bump_den z)), div_mul_eq_mul_div]

private theorem norm_unbump (z : Disk4) : ‖unbump z‖ = ‖z.val‖ / (8 - 7 * ‖z.val‖ / 4) := by
  rw [unbump, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos (by norm_num) (unbump_den z)), div_mul_eq_mul_div, one_mul]

private def bumped (z : Disk4) : Disk4 := ⟨bump z, by
  rw [mem_closedBall_zero_iff, norm_bump, div_le_iff₀ (bump_den z)]
  linarith [disk_bound z]⟩

private def unbumped (z : Disk4) : Disk4 := ⟨unbump z, by
  rw [mem_closedBall_zero_iff, norm_unbump, div_le_iff₀ (unbump_den z)]
  linarith [disk_bound z]⟩

private def diskStretch : Disk4 ≃ₜ Disk4 where
  toFun := bumped
  invFun := unbumped
  left_inv z := by
    apply Subtype.ext
    have hden := (unbump_den (bumped z)).ne'
    change 8 - 7 * ‖bump z‖ / 4 ≠ 0 at hden
    change unbump (bumped z) = z.val
    unfold unbump
    change ↑(1 / (8 - 7 * ‖bump z‖ / 4) : ℝ) * bump z = z.val
    rw [norm_bump, bump, ← mul_assoc, ← Complex.ofReal_mul]
    rw [norm_bump] at hden
    have h : 1 / (8 - 7 * (8 * ‖z.val‖ / (1 + 7 * ‖z.val‖ / 4)) / 4) *
        (8 / (1 + 7 * ‖z.val‖ / 4)) = (1 : ℝ) := by
      field_simp [(bump_den z).ne', hden]
      ring
    rw [h]
    simp
  right_inv z := by
    apply Subtype.ext
    have hden := (bump_den (unbumped z)).ne'
    change 1 + 7 * ‖unbump z‖ / 4 ≠ 0 at hden
    change ↑(8 / (1 + 7 * ‖unbump z‖ / 4) : ℝ) * unbump z = z.val
    rw [norm_unbump, unbump, ← mul_assoc, ← Complex.ofReal_mul]
    rw [norm_unbump] at hden
    have h : 8 / (1 + 7 * (‖z.val‖ / (8 - 7 * ‖z.val‖ / 4)) / 4) *
        (1 / (8 - 7 * ‖z.val‖ / 4)) = (1 : ℝ) := by
      set r := ‖z.val‖
      set d := 8 - 7 * r / 4 with hd
      have hd0 : d ≠ 0 := (unbump_den z).ne'
      have hdenEq : 1 + 7 * (r / d) / 4 = 8 / d := by
        calc
          _ = (d + 7 * r / 4) / d := by field_simp [hd0]
          _ = _ := by rw [hd]; ring
      rw [hdenEq]
      field_simp [hd0]
    rw [h]
    simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold bump
    fun_prop (disch := exact fun z => (bump_den z).ne')
  continuous_invFun := by
    apply Continuous.subtype_mk
    unfold unbump
    fun_prop (disch := exact fun z => (unbump_den z).ne')

private def prodHandle : Disk4 × ball (0 : ℂ) 4 ≃ₜ Handle :=
  (Homeomorph.Set.prod _ _).symm.trans (Homeomorph.setCongr (by
    ext z
    change (z.1 ∈ closedBall 0 4 ∧ z.2 ∈ ball 0 4) ↔ (‖z.1‖ ≤ 4 ∧ ‖z.2‖ < 4)
    rw [mem_closedBall_zero_iff, mem_ball_zero_iff]))

/-- Model α chart for cut R/2. This stretches only the base radius and fixes its
outer boundary after the prescribed linear rescaling. -/
def wideNormalization (Q : LevelTree) : OpenHandle Q ≃ₜ Handle :=
  let R := outerRadius (rootKinks Q)
  ((linearClosed R (outerRadius_pos _)).trans diskStretch).prodCongr
      (linearOpen normalRadius normal_pos) |>.trans prodHandle

theorem wideNormalization_root (Q : LevelTree) (a : OpenAttachingRegion Q) :
    (wideNormalization Q (standardAttachingMap Q a)).val.1 =
      ↑(4 / outerRadius (rootKinks Q) : ℝ) * a.1.val := by
  let R := outerRadius (rootKinks Q)
  let z : Disk4 := linearClosed R (outerRadius_pos _) (standardAttachingMap Q a).1
  change bump z = z.val
  have hz : ‖z.val‖ = 4 := by
    change ‖↑(4 / R : ℝ) * a.1.val‖ = 4
    rw [norm_scale R (outerRadius_pos _), mem_sphere_zero_iff_norm.mp a.1.property]
    exact mul_div_cancel_right₀ 4 (outerRadius_pos _).ne'
  norm_num [bump, hz]

theorem wideNormalization_normal (Q : LevelTree) (z : OpenHandle Q) :
    (wideNormalization Q z).val.2 = ↑(4 / normalRadius : ℝ) * z.2.val := rfl

theorem wideNormalization_protected (Q : LevelTree)
    (u : OpenCollar Q (outerRadius (rootKinks Q) / 2)) :
    wideNormalization Q u.val ∈ protectedCollar := by
  let R := outerRadius (rootKinks Q)
  let z : Disk4 := linearClosed R (outerRadius_pos _) u.val.1
  change 7 / 2 ≤ ‖bump z‖
  have h : 2 < ‖z.val‖ := by
    change 2 < ‖↑(4 / R : ℝ) * u.val.1.val‖
    rw [norm_scale R (outerRadius_pos _), lt_div_iff₀ (outerRadius_pos _)]
    have hu : R / 2 < ‖u.val.1.val‖ := u.property
    linarith
  rw [norm_bump, le_div_iff₀ (bump_den z)]
  linarith

end Poincare4D.R10F
