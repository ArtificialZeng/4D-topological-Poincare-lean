import B7ExteriorShell

/-! The radial clamp in the actual affine normal coordinates. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Set Topology
namespace Poincare4D.B7Exterior
open SmoothStageLead SeamCompression B7BBranch

/-- The radius of the new disk at the actual depth. -/
def inner (δ h lam : ℝ) (q : ℂ × ℂ) : ℝ := scale h lam q.1.im * δ

/-- The homotopy contracts a normal ray only when it is outside the new disk. -/
def clampFactor (δ h lam : ℝ) (p : unitInterval × (ℂ × ℂ)) : ℝ :=
  1 - (p.1 : ℝ) + (p.1 : ℝ) * (inner δ h lam p.2 / max (inner δ h lam p.2) ‖p.2.2‖)

def clampCoord (δ h lam : ℝ) (p : unitInterval × (ℂ × ℂ)) : ℂ × ℂ :=
  (p.2.1, clampFactor δ h lam p • p.2.2)

variable {δ h lam : ℝ} (hδ : 0 < δ) (hh : 0 < h) (hp : 0 < lam) (hl : lam < 1)

include hδ hh hp hl in
theorem inner_pos {q : ℂ × ℂ} (hq : q ∈ strip δ h) : 0 < inner δ h lam q :=
  mul_pos (scale_bounds hh hp hl hq.1 hq.2.1).1 hδ

include hδ hh hp hl in
theorem inner_le {q : ℂ × ℂ} (hq : q ∈ strip δ h) : inner δ h lam q ≤ δ := by
  simpa only [inner,one_mul] using mul_le_mul_of_nonneg_right (scale_bounds hh hp hl hq.1 hq.2.1).2 hδ.le

theorem clamp_zero (q : ℂ × ℂ) : clampCoord δ h lam (0,q) = q := by
  simp [clampCoord,clampFactor]

include hδ hh hp hl

theorem clamp_fixed {q : ℂ × ℂ} (hq : q ∈ strip δ h) (hn : ‖q.2‖ ≤ inner δ h lam q)
    (u : unitInterval) : clampCoord δ h lam (u,q) = q := by
  refine Prod.ext ?_ ?_
  · rfl
  change (1 - (u : ℝ) + (u : ℝ) * (inner δ h lam q / max (inner δ h lam q) ‖q.2‖)) • q.2 = q.2
  rw [max_eq_left hn,div_self (inner_pos hδ hh hp hl hq).ne',mul_one,sub_add_cancel,one_smul]

theorem clampFactor_pos {q : ℂ × ℂ} (hq : q ∈ strip δ h) (u : unitInterval) :
    0 < clampFactor δ h lam (u,q) := by
  have hb := inner_pos hδ hh hp hl hq
  have hq' : 0 < inner δ h lam q / max (inner δ h lam q) ‖q.2‖ :=
    div_pos hb (hb.trans_le (le_max_left _ _))
  change 0 < 1 - (u : ℝ) + (u : ℝ) * (inner δ h lam q / max (inner δ h lam q) ‖q.2‖)
  by_cases hu : (u : ℝ) = 0
  · simp [hu]
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr u.2.2)
      (mul_pos (lt_of_le_of_ne u.2.1 (Ne.symm hu)) hq')

theorem clamp_norm_of_ge {q : ℂ × ℂ} (hq : q ∈ strip δ h) (hn : inner δ h lam q ≤ ‖q.2‖)
    (u : unitInterval) : ‖(clampCoord δ h lam (u,q)).2‖ =
      (1 - (u : ℝ)) * ‖q.2‖ + (u : ℝ) * inner δ h lam q := by
  have hr := (inner_pos hδ hh hp hl hq).trans_le hn
  change ‖clampFactor δ h lam (u,q) • q.2‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (clampFactor_pos hδ hh hp hl hq u)]
  change (1 - (u : ℝ) + (u : ℝ) * (inner δ h lam q / max (inner δ h lam q) ‖q.2‖)) * ‖q.2‖ = _
  rw [max_eq_right hn,add_mul,mul_assoc,div_mul_cancel₀ _ hr.ne']

theorem clamp_norm_bounds {q : ℂ × ℂ} (hq : q ∈ strip δ h) (hn : inner δ h lam q ≤ ‖q.2‖)
    (u : unitInterval) : inner δ h lam q ≤ ‖(clampCoord δ h lam (u,q)).2‖ ∧
       ‖(clampCoord δ h lam (u,q)).2‖ ≤ ‖q.2‖ := by
  rw [clamp_norm_of_ge hδ hh hp hl hq hn]
  constructor
  · have hm := mul_nonneg (sub_nonneg.mpr u.2.2) (sub_nonneg.mpr hn)
    nlinarith only [hm]
  · have hm := mul_nonneg u.2.1 (sub_nonneg.mpr hn)
    nlinarith only [hm]

theorem clamp_in_strip {q : ℂ × ℂ} (hq : q ∈ strip δ h) (u : unitInterval) :
    clampCoord δ h lam (u,q) ∈ strip δ h := by
  refine ⟨hq.1,hq.2.1,?_⟩
  rcases le_total ‖q.2‖ (inner δ h lam q) with hn | hn
  · rw [clamp_fixed hδ hh hp hl hq hn]
    exact hq.2.2
  · exact (clamp_norm_bounds hδ hh hp hl hq hn u).2.trans hq.2.2

theorem clamp_one_in_compressed {q : ℂ × ℂ} (hq : q ∈ strip δ h) :
    clampCoord δ h lam (1,q) ∈ compressedStrip δ h lam := by
  refine ⟨hq.1,hq.2.1,?_⟩
  change ‖(clampCoord δ h lam (1,q)).2‖ ≤ inner δ h lam q
  rcases le_total ‖q.2‖ (inner δ h lam q) with hn | hn
  · rwa [clamp_fixed hδ hh hp hl hq hn]
  · rw [clamp_norm_of_ge hδ hh hp hl hq hn]
    simp

theorem clamp_cutoff {q : ℂ × ℂ} (hq : q ∈ strip δ h) (ht : q.1.im = h)
    (u : unitInterval) : clampCoord δ h lam (u,q) = q := by
  apply clamp_fixed hδ hh hp hl hq _ u
  simpa only [inner,ht,scale_at_cutoff hh,one_mul] using hq.2.2

theorem clamp_normal_zero_iff {q : ℂ × ℂ} (hq : q ∈ strip δ h) (u : unitInterval) :
    (clampCoord δ h lam (u,q)).2 = 0 ↔ q.2 = 0 := by
  change clampFactor δ h lam (u,q) • q.2 = 0 ↔ q.2 = 0
  exact ⟨fun h => (smul_eq_zero.mp h).resolve_left (clampFactor_pos hδ hh hp hl hq u).ne',
    fun hz => by rw [hz,smul_zero]⟩

theorem continuousOn_clampCoord :
    ContinuousOn (clampCoord δ h lam) (univ ×ˢ strip δ h) := by
  let b := fun p : unitInterval × (ℂ × ℂ) => inner δ h lam p.2
  have hb : Continuous b := ((continuous_scale h lam).comp
    (Complex.continuous_im.comp (continuous_fst.comp continuous_snd))).mul_const δ
  have hn : Continuous (fun p : unitInterval × (ℂ × ℂ) => ‖p.2.2‖) :=
    (continuous_snd.comp continuous_snd).norm
  have hd : ContinuousOn (fun p : unitInterval × (ℂ × ℂ) => b p / max (b p) ‖p.2.2‖)
      (univ ×ˢ strip δ h) := hb.continuousOn.div (hb.max hn).continuousOn
        fun p hp' => ((inner_pos hδ hh hp hl hp'.2).trans_le (le_max_left (b p) _)).ne'
  have hu : Continuous (fun p : unitInterval × (ℂ × ℂ) => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hc : ContinuousOn (clampFactor δ h lam) (univ ×ˢ strip δ h) :=
    ((continuous_const.sub hu).continuousOn).add (hu.continuousOn.mul hd)
  exact (continuous_fst.comp continuous_snd).continuousOn.prodMk
    (hc.smul (continuous_snd.comp continuous_snd).continuousOn)

end Poincare4D.B7Exterior
