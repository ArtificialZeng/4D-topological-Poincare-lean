import HolePlanarFlow
import HoleCollarScale

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleParam
open Set Topology
open Poincare4D.BingShrinking.Whitehead

/-- Planar position, physical height, strip-normal offset. -/
abbrev Bundle := PlaneRegion × (ℝ × ℝ)

def anchorHeight (H : ℝ × ℝ → ℝ) (b : Bundle) : ℝ := H (planarAnchor b.1.val)
def normalScale (b : Bundle) : ℝ := ‖WI (planarAnchor b.1.val).1‖ / wtr

def bundleRadius (H : ℝ × ℝ → ℝ) (j : ℝ) (b : Bundle) : ℝ :=
  max (planarOutward b.1.val / 4)
    (max (|normalScale b * b.2.2| / 4) (|b.2.1 - anchorHeight H b| / j))

theorem continuous_anchorHeight {H : ℝ × ℝ → ℝ} (hH : Continuous H) : Continuous (anchorHeight H) :=
  hH.comp (continuous_regionAnchor.comp continuous_fst)

theorem continuous_normalScale : Continuous normalScale :=
  ((continuous_WI.comp (continuous_fst.comp (continuous_regionAnchor.comp continuous_fst))).norm).div_const wtr

theorem continuous_bundleRadius {H : ℝ × ℝ → ℝ} (hH : Continuous H) (j : ℝ) : Continuous (bundleRadius H j) := by
  have ha : Continuous (fun b : Bundle => planarOutward b.1.val / 4) :=
    (continuous_regionOutward.comp continuous_fst).div_const 4
  have hn : Continuous (fun b : Bundle => |normalScale b * b.2.2| / 4) :=
    (continuous_normalScale.mul (continuous_snd.comp continuous_snd)).abs.div_const 4
  have hh : Continuous (fun b : Bundle => |b.2.1 - anchorHeight H b| / j) :=
    ((continuous_fst.comp continuous_snd).sub (continuous_anchorHeight hH)).abs.div_const j
  exact ha.max (hn.max hh)

theorem normalScale_pos (b : Bundle) : 0 < normalScale b :=
  div_pos (norm_WI_pos _) wtr_pos

theorem normalScale_ge (b : Bundle) : 32 ≤ normalScale b := by
  unfold normalScale
  rw [le_div_iff₀ wtr_pos]
  have hn := norm_WI_ge (planarAnchor b.1.val).1
  norm_num [wtr] at *
  exact hn

theorem bundleRadius_nonneg (H : ℝ × ℝ → ℝ) (j : ℝ) (b : Bundle) : 0 ≤ bundleRadius H j b :=
  (div_nonneg (planarOutward_nonneg b.1.property) (by norm_num : (0 : ℝ) ≤ 4)).trans (le_max_left _ _)

theorem outward_le_bundleRadius (H : ℝ × ℝ → ℝ) (j : ℝ) (b : Bundle) :
    planarOutward b.1.val ≤ 4 * bundleRadius H j b := by
  have h : planarOutward b.1.val / 4 ≤ bundleRadius H j b := le_max_left _ _
  linarith

theorem normal_le_bundleRadius (H : ℝ × ℝ → ℝ) (j : ℝ) (b : Bundle) :
    |normalScale b * b.2.2| ≤ 4 * bundleRadius H j b := by
  have h : |normalScale b * b.2.2| / 4 ≤ bundleRadius H j b :=
    (le_max_left _ _).trans (le_max_right _ _)
  linarith

theorem height_le_bundleRadius (H : ℝ × ℝ → ℝ) {j : ℝ} (hj : 0 < j) (b : Bundle) :
    |b.2.1 - anchorHeight H b| ≤ j * bundleRadius H j b := by
  have h : |b.2.1 - anchorHeight H b| / j ≤ bundleRadius H j b :=
    (le_max_right _ _).trans (le_max_right _ _)
  exact (div_le_iff₀ hj).mp h |>.trans_eq (mul_comm _ _)

theorem bundleRadius_zero_iff (H : ℝ × ℝ → ℝ) {j : ℝ} (hj : 0 < j) (b : Bundle) :
    bundleRadius H j b = 0 ↔ b.1.val ∈ truncDisk 2 ∧ b.2.1 = H b.1.val ∧ b.2.2 = 0 := by
  constructor
  · intro hz
    have ha := outward_le_bundleRadius H j b
    rw [hz, mul_zero] at ha
    have ha0 : planarOutward b.1.val = 0 := le_antisymm ha (planarOutward_nonneg b.1.property)
    have hd := (planarOutward_zero_iff b.1.property).mp ha0
    have hn := normal_le_bundleRadius H j b
    rw [hz, mul_zero] at hn
    have hn0 : normalScale b * b.2.2 = 0 := abs_eq_zero.mp (le_antisymm hn (abs_nonneg _))
    have hn' : b.2.2 = 0 := (mul_eq_zero.mp hn0).resolve_left (normalScale_pos b).ne'
    have hh := height_le_bundleRadius H hj b
    rw [hz, mul_zero] at hh
    have hh0 : b.2.1 = anchorHeight H b := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))
    have hh' : anchorHeight H b = H b.1.val := by unfold anchorHeight; rw [planarAnchor_of_disk hd]
    exact ⟨hd, hh0.trans hh', hn'⟩
  · rintro ⟨hd, hh, hn⟩
    have hh' : anchorHeight H b = H b.1.val := by unfold anchorHeight; rw [planarAnchor_of_disk hd]
    simp [bundleRadius, planarOutward_of_disk hd, hh', hh, hn]

end Poincare4D.IdealDesign.HoleParam
