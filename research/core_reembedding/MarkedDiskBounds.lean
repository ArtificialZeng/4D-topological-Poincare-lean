import MarkedAuxiliaryDisk
import ConnectedFingerStart

/-! Whole-disk bounds in the SAME smooth initial coordinates used by the
actual finite core. They permit transport of the entire marked disk, not
just its center or its exit arc, through the already chosen free chart. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.CoreReembedding.MarkedDiskBounds
open Set Metric Topology KinkyPlumbing
open RelativeConnectedFinger (a a_pos)
open MarkedAuxiliaryDisk

def height (p : Disk) : ℝ := b + p.1
def baseReal (p : Disk) : ℝ := -1 + (p.2 : ℝ) / ((height p) ^ 2 + a)
def normalized (p : Disk) : Ambient :=
  (ConnectedFingerStart.neighborhood a_pos).symm (diskMap p)

theorem normalized_formula (p : Disk) : normalized p =
    (⟨baseReal p, height p⟩,
      ⟨1 - (baseReal p) ^ 2, (p.1 : ℝ) * (p.2 : ℝ) - baseReal p * ((baseReal p) ^ 2 - 1)⟩) := by
  have hd := ConnectedFingerStart.denominator_pos a_pos (height p)
  have he : (-((height p) ^ 2 + a) + (p.2 : ℝ)) / ((height p) ^ 2 + a) = baseReal p := by
    dsimp [baseReal]
    field_simp
  simp only [height, neg_add_rev] at he
  apply Prod.ext <;> apply Complex.ext <;>
    simp [normalized, ConnectedFingerStart.neighborhood, ConnectedFingerStart.backward,
      diskMap, ContinuousMap.coe_mk, raw, height, he]

theorem height_bounds (p : Disk) : 3 * b / 4 ≤ height p ∧ height p ≤ 5 * b / 4 := by
  have hu := p.1.property
  dsimp [height]
  constructor <;> linarith [hu.1, hu.2]

theorem denominator_lower (p : Disk) : 9 * a / 8 ≤ (height p) ^ 2 + a := by
  have hlo := (height_bounds p).1
  have hy : (3 * b / 4) ^ 2 ≤ (height p) ^ 2 := by nlinarith [b_pos]
  have he : (3 * b / 4) ^ 2 = 9 * a / 64 := by nlinarith [b_sq]
  linarith [a_pos]

theorem baseReal_bounds (p : Disk) : -1 ≤ baseReal p ∧ baseReal p ≤ 5 / 3 := by
  have hd := ConnectedFingerStart.denominator_pos a_pos (height p)
  have hq := p.2.property
  have hlow := div_nonneg hq.1 hd.le
  have hupp : (p.2 : ℝ) / ((height p) ^ 2 + a) ≤ 8 / 3 := by
    apply (div_le_iff₀ hd).mpr
    nlinarith [denominator_lower p, hq.2]
  dsimp [baseReal]
  constructor <;> linarith

theorem base_norm (p : Disk) : ‖(normalized p).1‖ < 7 / 4 := by
  rw [normalized_formula]
  have hb := baseReal_bounds p
  have hy := height_bounds p
  have hbx : |baseReal p| ≤ 5 / 3 := abs_le.mpr ⟨by linarith, hb.2⟩
  have hby : |height p| ≤ 5 * b / 4 := abs_le.mpr ⟨by linarith [b_pos], hy.2⟩
  have hnorm := Complex.norm_le_abs_re_add_abs_im (⟨baseReal p, height p⟩ : Plane)
  norm_num [b] at hby
  exact lt_of_le_of_lt hnorm (by change |baseReal p| + |height p| < 7 / 4; linarith)

theorem normal_norm (p : Disk) : ‖(normalized p).2‖ < 32 := by
  rw [normalized_formula]
  have hb := baseReal_bounds p
  have hx : |baseReal p| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsq : (baseReal p) ^ 2 ≤ 4 := by
    have hh := sq_le_sq.mpr (show |baseReal p| ≤ |(2 : ℝ)| by simpa using hx)
    norm_num at hh
    exact hh
  have hfirst : |1 - (baseReal p) ^ 2| ≤ 5 :=
    abs_le.mpr ⟨by linarith, by nlinarith [sq_nonneg (baseReal p)]⟩
  have hfactor : |(baseReal p) ^ 2 - 1| ≤ 5 := by simpa only [abs_sub_comm] using hfirst
  have hprod : |baseReal p * ((baseReal p) ^ 2 - 1)| ≤ 10 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (baseReal p), abs_nonneg ((baseReal p) ^ 2 - 1)]
  have hu : |(p.1 : ℝ)| ≤ 1 := by
    have hh := p.1.property
    norm_num [b] at hh
    exact abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hq : |(p.2 : ℝ)| ≤ 1 := by
    have hh := p.2.property
    norm_num [a] at hh
    exact abs_le.mpr ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have huq : |(p.1 : ℝ) * (p.2 : ℝ)| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (p.1 : ℝ), abs_nonneg (p.2 : ℝ)]
  have hsub := abs_sub ((p.1 : ℝ) * (p.2 : ℝ)) (baseReal p * ((baseReal p) ^ 2 - 1))
  have hnorm := Complex.norm_le_abs_re_add_abs_im
    (⟨1 - (baseReal p) ^ 2, (p.1 : ℝ) * (p.2 : ℝ) - baseReal p * ((baseReal p) ^ 2 - 1)⟩ : Plane)
  change ‖(⟨1 - (baseReal p) ^ 2, (p.1 : ℝ) * (p.2 : ℝ) - baseReal p * ((baseReal p) ^ 2 - 1)⟩ : Plane)‖ < 32
  linarith

theorem whole_norm (p : Disk) : ‖normalized p‖ < 32 := by
  rw [Prod.norm_def]
  exact max_lt ((base_norm p).trans (by norm_num)) (normal_norm p)

end Poincare4D.CoreReembedding.MarkedDiskBounds
