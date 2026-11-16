import B2SLocalStatements
noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff
namespace Poincare4D.B2S

/-- The exact no-equal-radius-double-points condition needed by the lead's route. -/
def RadialSeparation (F : ℂ → E4) : Prop :=
  ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → F z = F w → ‖z‖ = ‖w‖ → z = w

theorem rings_injective_of_radial_separation {F : ℂ → E4} (hF : RadialSeparation F)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    Injective (fun z : Circle => F (r • z.val)) := by
  intro z w h
  have hz : ‖z.val‖ = 1 := by simp
  have hw : ‖w.val‖ = 1 := by simp
  have hrz : ‖r • z.val‖ = r := by simp [abs_of_pos hr]
  have hrw : ‖r • w.val‖ = r := by simp [abs_of_pos hr]
  have he : r • z.val = r • w.val :=
    hF _ _ (hrz.le.trans hr1) (hrw.le.trans hr1) h (hrz.trans hrw.symm)
  have hd : r • (z.val-w.val) = 0 := by rw [smul_sub,he,sub_self]
  apply Subtype.ext
  exact sub_eq_zero.mp ((smul_eq_zero.mp hd).resolve_left (ne_of_gt hr))

/-- Off-diagonal coincidences may remain when their radii differ. -/
theorem radial_separation_of_different_radii {F : ℂ → E4}
    (h : ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → z ≠ w → F z = F w → ‖z‖ ≠ ‖w‖) :
    RadialSeparation F := by
  intro z w hz hw he hn
  by_contra hne
  exact h z w hz hw hne he hn

def standardDisk (z : ℂ) : E4 := (z,0)

theorem standardDisk_smooth : ContDiff ℝ ∞ standardDisk := by
  unfold standardDisk
  fun_prop

theorem standardDisk_radial : RadialSeparation standardDisk := by
  intro z w _ _ he _
  exact congrArg Prod.fst he

theorem standardDisk_rings {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    Injective (fun z : Circle => standardDisk (r • z.val)) :=
  rings_injective_of_radial_separation standardDisk_radial hr hr1

/-- The standard filling has no off-diagonal double points at all. -/
theorem standardDisk_double_points :
    {zw : ℂ × ℂ | zw.1 ≠ zw.2 ∧ standardDisk zw.1 = standardDisk zw.2} = ∅ := by
  ext zw
  simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false,not_and]
  intro hne he
  exact hne (congrArg Prod.fst he)
end Poincare4D.B2S
