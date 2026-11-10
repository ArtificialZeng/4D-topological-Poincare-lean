import HoleCoreParam
import HoleBoundaryFibre

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Poincare4D.IdealDesign.HoleRound
open Set Topology

/-- Retraction of the plane onto the closed unit disk. -/
def clamp (z : ℂ) : ℂ := (max 1 ‖z‖)⁻¹ • z

/-- Outward-normal flow off the disk, stationary on its interior. -/
def push (t : ℝ) (z : ℂ) : ℂ := clamp z + t • (z - clamp z)

theorem max_norm_pos (z : ℂ) : 0 < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem continuous_clamp : Continuous clamp :=
  ((continuous_const.max continuous_norm).inv₀ (fun z => (max_norm_pos z).ne')).smul continuous_id

theorem continuous_push : Continuous (fun p : ℝ × ℂ => push p.1 p.2) :=
  (continuous_clamp.comp continuous_snd).add
    (continuous_fst.smul (continuous_snd.sub (continuous_clamp.comp continuous_snd)))

theorem clamp_of_le {z : ℂ} (hz : ‖z‖ ≤ 1) : clamp z = z := by simp [clamp, max_eq_left hz]

theorem push_of_le (t : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) : push t z = z := by simp [push, clamp_of_le hz]

theorem push_one (z : ℂ) : push 1 z = z := by simp [push]

theorem push_of_ge (t : ℝ) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    push t z = (‖z‖⁻¹ + t * (1 - ‖z‖⁻¹)) • z := by
  unfold push clamp
  rw [max_eq_right hz]
  module

theorem norm_push_of_ge {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖push t z‖ = 1 + t * (‖z‖ - 1) := by
  have hn : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz
  have hi : ‖z‖⁻¹ ≤ 1 := (inv_le_one₀ hn).mpr hz
  have hc : 0 ≤ ‖z‖⁻¹ + t * (1 - ‖z‖⁻¹) := add_nonneg (inv_nonneg.mpr hn.le) (mul_nonneg ht (by linarith))
  rw [push_of_ge t hz, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  field_simp

theorem clamp_push {t : ℝ} (ht : 0 ≤ t) (z : ℂ) : clamp (push t z) = clamp z := by
  by_cases hz : ‖z‖ ≤ 1
  · rw [push_of_le t hz]
  · have hz' : 1 ≤ ‖z‖ := (lt_of_not_ge hz).le
    have hn : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz'
    have hnorm : 1 ≤ ‖push t z‖ := by rw [norm_push_of_ge ht hz']; nlinarith
    have hp : 0 < 1 + t * (‖z‖ - 1) := by nlinarith
    unfold clamp
    rw [max_eq_right hnorm, max_eq_right hz', norm_push_of_ge ht hz', push_of_ge t hz', smul_smul]
    congr 1
    field_simp

theorem push_push {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (z : ℂ) :
    push s (push t z) = push (s * t) z := by
  change clamp (push t z) + s • (push t z - clamp (push t z)) = clamp z + (s * t) • (z - clamp z)
  rw [clamp_push ht]
  unfold push
  module

def outward (z : ℂ) : ℝ := max (‖z‖ - 1) 0

theorem outward_nonneg (z : ℂ) : 0 ≤ outward z := le_max_right _ _

theorem outward_push {t : ℝ} (ht : 0 ≤ t) (z : ℂ) : outward (push t z) = t * outward z := by
  by_cases hz : ‖z‖ ≤ 1
  · rw [push_of_le t hz]
    have ho : outward z = 0 := max_eq_right (by linarith)
    rw [ho, mul_zero]
  · have hz' : 1 ≤ ‖z‖ := (lt_of_not_ge hz).le
    unfold outward
    rw [norm_push_of_ge ht hz', max_eq_left (by linarith : 0 ≤ ‖z‖ - 1),
      max_eq_left (by nlinarith : 0 ≤ 1 + t * (‖z‖ - 1) - 1)]
    ring

abbrev Space := ℂ × ℂ

def flow (t : ℝ) (x : Space) : Space := (push t x.1, t • x.2)
def radius (x : Space) : ℝ := max (outward x.1) ‖x.2‖

theorem continuous_flow : Continuous (fun p : ℝ × Space => flow p.1 p.2) :=
  (continuous_push.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
    (continuous_fst.smul (continuous_snd.comp continuous_snd))

theorem continuous_radius : Continuous radius :=
  (((continuous_norm.comp continuous_fst).sub continuous_const).max continuous_const).max
    (continuous_norm.comp continuous_snd)

theorem radius_nonneg (x : Space) : 0 ≤ radius x := le_trans (norm_nonneg _) (le_max_right _ _)

theorem radius_flow {t : ℝ} (ht : 0 ≤ t) (x : Space) : radius (flow t x) = t * radius x := by
  unfold radius flow
  rw [outward_push ht, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, mul_max_of_nonneg _ _ ht]

theorem flow_one (x : Space) : flow 1 x = x := by simp [flow, push_one]

theorem flow_flow {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : Space) :
    flow s (flow t x) = flow (s * t) x := by
  simp only [flow, push_push hs ht, smul_smul]

theorem radius_zero_iff (x : Space) : radius x = 0 ↔ ‖x.1‖ ≤ 1 ∧ x.2 = 0 := by
  constructor
  · intro h
    have hu : ‖x.1‖ - 1 ≤ 0 := (le_max_left _ _).trans ((le_max_left _ _).trans h.le)
    have hv : ‖x.2‖ ≤ 0 := (le_max_right _ _).trans h.le
    exact ⟨by linarith, norm_eq_zero.mp (le_antisymm hv (norm_nonneg _))⟩
  · rintro ⟨hu, hv⟩
    unfold radius outward
    rw [hv, norm_zero, max_eq_right (by linarith : ‖x.1‖ - 1 ≤ 0), max_self]

end Poincare4D.IdealDesign.HoleRound
