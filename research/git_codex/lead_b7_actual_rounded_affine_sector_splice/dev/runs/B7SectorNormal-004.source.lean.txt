import B7SectorRadial
import B7RimSectors

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff
namespace Poincare4D.B7SectorSplice

open SSRimCharts (polar norm_polar polar_argNear polar_reconstruct forwardNormal)
open SmoothStageLead (argNear)
open GlobalSelfPlumbing (Ambient)
open B7RimGerm (radialDepth)

variable (P : Scale)

def angle (u : ℂ) : ℝ := u.arg + Real.pi / 4

/-- The two-dimensional splice, with input in the existing rotated normal sector. -/
def normal (u : ℂ) : ℂ := -polar (R P ‖u‖) (K P ‖u‖ * angle u)

theorem normal_zero : normal P 0 = 0 := by simp [normal, R_zero, polar]

theorem angle_bounds {u : ℂ} (hu : u ∈ SSLeafPow.sector) :
    -Real.pi / 2 ≤ angle u ∧ angle u ≤ Real.pi := by
  obtain ⟨hl,hr⟩ := abs_le.mp (SSLeafPow.sector_arg hu)
  unfold angle
  constructor <;> linarith

theorem scaled_angle_bounds {u : ℂ} (hu : u ∈ SSLeafPow.sector) :
    -Real.pi < K P ‖u‖ * angle u ∧ K P ‖u‖ * angle u ≤ Real.pi := by
  obtain ⟨hl,hr⟩ := angle_bounds hu
  obtain ⟨kl,kr⟩ := K_bounds P ‖u‖
  have hp : 0 ≤ K P ‖u‖ := by linarith
  constructor
  · calc
      -Real.pi < -Real.pi / 2 := by linarith [Real.pi_pos]
      _ ≤ K P ‖u‖ * (-Real.pi / 2) := by nlinarith [Real.pi_pos]
      _ ≤ _ := mul_le_mul_of_nonneg_left hl hp
  · exact (mul_le_mul_of_nonneg_left hr hp).trans
      (by simpa using mul_le_mul_of_nonneg_right kr Real.pi_pos.le)

theorem norm_normal (u : ℂ) : ‖normal P u‖ = R P ‖u‖ := by
  have h : 0 ≤ R P ‖u‖ := by
    rcases (norm_nonneg u).eq_or_lt with h | h
    · rw [← h, R_zero]
    · exact (R_pos P h).le
  rw [normal, norm_neg, norm_polar h]

theorem normal_injOn : InjOn (normal P) SSLeafPow.sector := by
  intro u hu v hv h
  have hn : ‖u‖ = ‖v‖ :=
    (R_strictMono P).injOn (norm_nonneg u) (norm_nonneg v)
      ((norm_normal P u).symm.trans ((congrArg norm h).trans (norm_normal P v)))
  by_cases hzero : u = 0
  · exact hzero.trans (norm_eq_zero.mp (by rw [← hn, hzero, norm_zero])).symm
  have hp := R_pos P (norm_pos_iff.mpr hzero)
  have read (w : ℂ) (hw : w ∈ SSLeafPow.sector) (hwpos : 0 < R P ‖w‖) :
      (-normal P w).arg = K P ‖w‖ * angle w := by
    have ha := scaled_angle_bounds P hw
    have he : (polar (R P ‖w‖) (K P ‖w‖ * angle w)).arg = K P ‖w‖ * angle w := by
      rw [polar, Complex.arg_real_mul _ hwpos, Circle.coe_exp, Complex.arg_exp]
      rw [Complex.mul_im]
      simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re,
        mul_one, mul_zero, add_zero]
      exact (toIocMod_eq_self (by positivity : 0 < 2 * Real.pi)).2 (by
        change -Real.pi < _ ∧ _ ≤ -Real.pi + 2 * Real.pi
        exact ⟨ha.1, by linarith [ha.2]⟩)
    simpa [normal] using he
  have hang := congrArg (fun z : ℂ => (-z).arg) h
  rw [read u hu hp, read v hv (hn ▸ hp), ← hn] at hang
  have hk : K P ‖u‖ ≠ 0 := ne_of_gt (by linarith [(K_bounds P ‖u‖).1])
  have ha := mul_left_cancel₀ hk hang
  have harg : u.arg = v.arg := by unfold angle at ha; linarith
  simpa [argNear, hn, harg] using (polar_reconstruct 0 u).symm.trans
    (show polar ‖u‖ (argNear 0 u) = v by simpa [argNear, hn, harg] using polar_reconstruct 0 v)

theorem normal_near {u : ℂ} (hu : u ∈ SSLeafPow.sector) (hs : ‖u‖ ≤ P.a) :
    normal P u = B7RimGerm.Y P.c (SSLeafPow.pow23 u) := by
  rw [normal, R_near P hs, K_near P hs, B7RimGerm.targetNormal_polar P.c hu,
    B7RimGerm.norm_pow23]
  rfl

theorem normal_far (δ : ℝ) (q : Ambient) (hs : P.b ≤ ‖forwardNormal δ q‖) :
    normal P (forwardNormal δ q) = (P.lam : ℂ) * radialDepth δ q := by
  rw [normal, R_far P hs, K_far P hs, one_mul, B7RimGerm.originalNormal_polar]
  simp only [polar, Complex.ofReal_mul, mul_neg, mul_assoc]
  rfl

theorem polar_im (r θ : ℝ) : (polar r θ).im = r * Real.sin θ := by
  unfold polar
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I]
  simp [Complex.mul_im, Complex.add_im, Complex.mul_re, -Complex.ofReal_sin]

theorem polar_re (r θ : ℝ) : (polar r θ).re = r * Real.cos θ := by
  unfold polar
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I]
  simp [Complex.mul_re, Complex.add_re, Complex.mul_im, -Complex.ofReal_cos]

theorem normal_im (u : ℂ) :
    (normal P u).im = -(R P ‖u‖ * Real.sin (K P ‖u‖ * angle u)) := by
  rw [normal, Complex.neg_im, polar_im]

theorem child_depth {u : ℂ} (hu : u ∈ SSLeafPow.sector) (hn : u ≠ 0)
    (h : angle u < 0) : 0 < (normal P u).im := by
  have hk : 0 < K P ‖u‖ := by linarith [(K_bounds P ‖u‖).1]
  have hsin := Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg hk h)
    (scaled_angle_bounds P hu).1
  rw [normal_im]
  exact neg_pos.mpr (mul_neg_of_pos_of_neg (R_pos P (norm_pos_iff.mpr hn)) hsin)

theorem parent_depth {u : ℂ} (hu : u ∈ SSLeafPow.sector) (hn : u ≠ 0)
    (h : 0 < angle u) :
    (normal P u).im ≤ 0 ∧
      ((normal P u).im = 0 ↔ angle u = Real.pi ∧ K P ‖u‖ = 1) := by
  have hk : 0 < K P ‖u‖ := by linarith [(K_bounds P ‖u‖).1]
  have hp := mul_pos hk h
  have hm := (scaled_angle_bounds P hu).2
  have hr := R_pos P (norm_pos_iff.mpr hn)
  refine ⟨?_,?_⟩
  · rw [normal_im]
    exact neg_nonpos.mpr (mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi hp.le hm))
  constructor
  · intro hz
    have he : K P ‖u‖ * angle u = Real.pi := by
      by_contra hn'
      have hsin := Real.sin_pos_of_pos_of_lt_pi hp (lt_of_le_of_ne hm hn')
      rw [normal_im] at hz
      linarith [mul_pos hr hsin]
    have hK := (K_bounds P ‖u‖).2
    have hAng := (angle_bounds hu).2
    constructor
    · exact le_antisymm hAng (by nlinarith [mul_nonneg (sub_nonneg.mpr hK) h.le])
    · exact le_antisymm hK (by nlinarith [mul_nonneg hk.le (sub_nonneg.mpr hAng)])
  · rintro ⟨ha,hk⟩
    simp [normal_im, ha, hk, Real.sin_pi]

theorem normal_contDiffAt {u : ℂ} (hu : u ∈ SSLeafPow.sector) (hn : u ≠ 0) :
    ContDiffAt ℝ ∞ (normal P) u := by
  have hn' : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) u := contDiffAt_norm ℝ hn
  have ha : ContDiffAt ℝ ∞ angle u := by
    change ContDiffAt ℝ ∞ (fun z : ℂ => z.arg + Real.pi/4) u
    simpa [argNear] using
      (SSRimCompat.contDiffAt_argNear 0 (z := u)
        (by simpa using SSRimCompat.sector_mem_slitPlane hu hn)).add
        (contDiffAt_const (c := Real.pi/4))
  have hR := (R_smooth P (norm_pos_iff.mpr hn)).comp u hn'
  have hθ := (((K_smooth P).contDiffAt).comp u hn').mul ha
  have hcos := Real.contDiff_cos.contDiffAt.comp u hθ
  have hsin := Real.contDiff_sin.contDiffAt.comp u hθ
  have hre : ContDiffAt ℝ ∞ (fun z => (normal P z).re) u := by
    simpa only [normal, Complex.neg_re, polar_re, Function.comp_def] using (hR.mul hcos).neg
  have him : ContDiffAt ℝ ∞ (fun z => (normal P z).im) u := by
    simpa only [normal_im, Function.comp_def] using (hR.mul hsin).neg
  have he : (fun z : ℂ => ((normal P z).re : ℂ) + ((normal P z).im : ℂ) * Complex.I) =
      normal P := funext (fun _ => Complex.re_add_im _)
  rw [← he]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp u hre).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp u him).mul contDiffAt_const)

theorem normal_continuousOn : ContinuousOn (normal P) SSLeafPow.sector := by
  intro u hu
  by_cases hn : u = 0
  · subst u
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt, normal_zero]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_normal]
    have h := ((R_continuous P).comp continuous_norm).continuousAt (x := (0 : ℂ))
    simpa [ContinuousAt, Function.comp_def, R_zero] using h
  · exact ((normal_contDiffAt P hu hn).continuousAt).continuousWithinAt

end Poincare4D.B7SectorSplice
