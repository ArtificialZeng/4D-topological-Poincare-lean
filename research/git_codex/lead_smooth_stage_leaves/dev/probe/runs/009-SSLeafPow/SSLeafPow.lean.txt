import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic
noncomputable section
open Set Complex Topology
open scoped ContDiff
namespace Poincare4D.SSLeafPow

def sector : Set ℂ := {u | u = 0 ∨ |u.arg| ≤ 3 * Real.pi / 4}
def halfPlane : Set ℂ := {w | 0 ≤ w.re}
def pow23 (u : ℂ) : ℂ := u ^ (2 / 3 : ℂ)
def pow32 (w : ℂ) : ℂ := w ^ (3 / 2 : ℂ)

theorem sector_arg {u : ℂ} (h : u ∈ sector) : |u.arg| ≤ 3 * Real.pi / 4 := by
  rcases h with rfl | h
  · simp only [arg_zero, abs_zero]; positivity
  · exact h

theorem arg_pow_real {u : ℂ} (hu : u ≠ 0) (r : ℝ)
    (hl : -Real.pi < u.arg * r) (hr : u.arg * r ≤ Real.pi) :
    (u ^ (r : ℂ)).arg = u.arg * r := by
  have hi : (log u * (r : ℂ)).im = u.arg * r := by simp [mul_im, log_im]
  rw [cpow_def_of_ne_zero hu, ← log_im, log_exp (hi ▸ hl) (hi ▸ hr), hi]

theorem arg_pow23 {u : ℂ} (hu : u ∈ sector) : (pow23 u).arg = u.arg * (2 / 3) := by
  by_cases hz : u = 0
  · subst u; norm_num [pow23]
  have h := abs_le.mp (sector_arg hu)
  simpa only [pow23, ofReal_div, ofReal_ofNat] using
    (arg_pow_real hz (2 / 3) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))

theorem endpoint {u : ℂ} (h : |u.arg| = 3 * Real.pi / 4) :
    |(pow23 u).arg| = Real.pi / 2 := by
  rw [arg_pow23 (Or.inr h.le), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3), h]
  ring

theorem pow23_mem {u : ℂ} (h : u ∈ sector) : pow23 u ∈ halfPlane := by
  apply abs_arg_le_pi_div_two_iff.mp
  rw [arg_pow23 h, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
  linarith [sector_arg h]

theorem arg_pow32 {w : ℂ} (hw : w ∈ halfPlane) : (pow32 w).arg = w.arg * (3 / 2) := by
  by_cases hz : w = 0
  · subst w; norm_num [pow32]
  have h := abs_le.mp (abs_arg_le_pi_div_two_iff.mpr hw)
  simpa only [pow32, ofReal_div, ofReal_ofNat] using
    (arg_pow_real hz (3 / 2) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))

theorem pow32_mem {w : ℂ} (h : w ∈ halfPlane) : pow32 w ∈ sector := by
  right
  rw [arg_pow32 h, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  linarith [abs_arg_le_pi_div_two_iff.mpr h]

theorem pow32_pow23 {u : ℂ} (h : u ∈ sector) : pow32 (pow23 u) = u := by
  have hb := abs_le.mp (sector_arg h)
  have hi : (log u * (2 / 3 : ℂ)).im = u.arg * (2 / 3) := by simp [mul_im, log_im]
  have hl : -Real.pi < (log u * (2 / 3 : ℂ)).im := by rw [hi]; linarith [Real.pi_pos]
  have hr : (log u * (2 / 3 : ℂ)).im ≤ Real.pi := by rw [hi]; linarith [Real.pi_pos]
  simpa [pow32, pow23] using (cpow_mul (x := u) (y := (2 / 3 : ℂ)) (3 / 2) hl hr).symm

theorem pow23_pow32 {w : ℂ} (h : w ∈ halfPlane) : pow23 (pow32 w) = w := by
  have hb := abs_le.mp (abs_arg_le_pi_div_two_iff.mpr h)
  have hi : (log w * (3 / 2 : ℂ)).im = w.arg * (3 / 2) := by simp [mul_im, log_im]
  have hl : -Real.pi < (log w * (3 / 2 : ℂ)).im := by rw [hi]; linarith [Real.pi_pos]
  have hr : (log w * (3 / 2 : ℂ)).im ≤ Real.pi := by rw [hi]; linarith [Real.pi_pos]
  simpa [pow32, pow23] using (cpow_mul (x := w) (y := (3 / 2 : ℂ)) (2 / 3) hl hr).symm

theorem continuousAt_pow23 {u : ℂ} (h : u ∈ sector) : ContinuousAt pow23 u := by
  by_cases hz : u = 0
  · subst u
    exact continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by norm_num)
  apply continuousAt_cpow_const
  apply mem_slitPlane_iff_arg.mpr
  refine ⟨?_, hz⟩
  have hb := (abs_le.mp (sector_arg h)).2
  intro he; rw [he] at hb; linarith [Real.pi_pos]

theorem continuousAt_pow32 {w : ℂ} (h : w ∈ halfPlane) : ContinuousAt pow32 w :=
  continuousAt_cpow_const_of_re_pos (Or.inl h) (by norm_num)

def sectorHomeomorph : sector ≃ₜ halfPlane where
  toFun u := ⟨pow23 u, pow23_mem u.property⟩
  invFun w := ⟨pow32 w, pow32_mem w.property⟩
  left_inv u := Subtype.ext (pow32_pow23 u.property)
  right_inv w := Subtype.ext (pow23_pow32 w.property)
  continuous_toFun := (continuous_iff_continuousAt.mpr fun u =>
    (continuousAt_pow23 u.property).comp continuous_subtype_val.continuousAt).subtype_mk _
  continuous_invFun := (continuous_iff_continuousAt.mpr fun w =>
    (continuousAt_pow32 w.property).comp continuous_subtype_val.continuousAt).subtype_mk _

theorem contDiffOn_cpow (r : ℂ) : ContDiffOn ℝ ∞ (fun u : ℂ => u ^ r) (slitPlane ∩ {u | u ≠ 0}) := by
  intro u hu
  have hs : u ∈ slitPlane := hu.1
  have hl : ContDiffAt ℝ ∞ log u := (contDiffAt_log hs).restrict_scalars ℝ
  have he : ContDiffAt ℝ ∞ (fun z : ℂ => exp (log z * r)) u :=
    (contDiff_exp : ContDiff ℝ ∞ exp).contDiffAt.comp u (hl.mul contDiffAt_const)
  apply (he.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [eventually_ne_nhds (slitPlane_ne_zero hs)] with z hz
  exact cpow_def_of_ne_zero hz r

theorem contDiffOn_pow23 : ContDiffOn ℝ ∞ pow23 (slitPlane ∩ {u | u ≠ 0}) := contDiffOn_cpow _
theorem contDiffOn_pow32 : ContDiffOn ℝ ∞ pow32 (slitPlane ∩ {u | u ≠ 0}) := contDiffOn_cpow _
end Poincare4D.SSLeafPow
