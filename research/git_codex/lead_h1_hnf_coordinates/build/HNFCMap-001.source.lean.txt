import HNFCProfile

noncomputable section
set_option autoImplicit false
open Set Filter Function Topology
open scoped ContDiff Manifold
namespace Poincare4D.H1.Handle.HNFC

def radialCoeff (f : ℝ → ℝ) (t : ℝ) : ℝ := if t = 0 then 1 else f t / t

def radial {k : ℕ} (f : ℝ → ℝ) (x : Disk k) : Disk k := radialCoeff f ‖x‖ • x

theorem radialCoeff_pos {f : ℝ → ℝ} (hf : ∀ t > 0, 0 < f t) {t : ℝ} (ht : 0 ≤ t) :
    0 < radialCoeff f t := by
  by_cases h : t = 0
  · simp [radialCoeff, h]
  · simp only [radialCoeff, ite_eq_right h]
    exact div_pos (hf t (lt_of_le_of_ne ht (Ne.symm h))) (lt_of_le_of_ne ht (Ne.symm h))

theorem radial_zero {k : ℕ} (f : ℝ → ℝ) : radial f (0 : Disk k) = 0 := by simp [radial]

theorem radial_eq {k : ℕ} {f : ℝ → ℝ} (hf : ∀ t ≤ 1, f t = t)
    {x : Disk k} (hx : ‖x‖ ≤ 1) : radial f x = x := by
  by_cases h : ‖x‖ = 0
  · simp [radial, radialCoeff, h]
  · simp [radial, radialCoeff, h, hf _ hx]

theorem norm_radial {k : ℕ} {f : ℝ → ℝ} (h0 : f 0 = 0)
    (hf : ∀ t > 0, 0 < f t) (x : Disk k) : ‖radial f x‖ = f ‖x‖ := by
  by_cases h : ‖x‖ = 0
  · simp [radial, radialCoeff, h, h0]
  · have hp := radialCoeff_pos hf (norm_nonneg x)
    rw [radial, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    simp [radialCoeff, h]

theorem radial_smooth {k : ℕ} {f : ℝ → ℝ} (hs : ContDiff ℝ ∞ f)
    (hf : ∀ t ≤ 1, f t = t) : ContDiff ℝ ∞ (radial (k := k) f) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply contDiffAt_id.congr_of_eventuallyEq
    have he : ∀ᶠ y : Disk k in 𝓝 0, ‖y‖ < 1 :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const (by simp)
    filter_upwards [he] with y hy
    exact radial_eq hf hy.le
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hnsm : ContDiffAt ℝ ∞ norm x := contDiffAt_norm ℝ hx
    have hd : ContDiffAt ℝ ∞ (fun y : Disk k => (f ‖y‖ / ‖y‖) • y) x :=
      ((hs.contDiffAt.comp x hnsm).div hnsm hn).smul contDiffAt_id
    apply hd.congr_of_eventuallyEq
    filter_upwards [continuous_norm.continuousAt.eventually_ne hn] with y hy
    simp [radial, radialCoeff, hy]

theorem radial_comp {k : ℕ} {f g : ℝ → ℝ} (hg0 : g 0 = 0)
    (hg : ∀ t > 0, 0 < g t) (hfg : ∀ t, f (g t) = t) (x : Disk k) :
    radial f (radial g x) = x := by
  by_cases hx : x = 0
  · simp [hx, radial_zero]
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hp := hg ‖x‖ (norm_pos_iff.mpr hx)
    rw [radial, norm_radial hg0 hg]
    simp only [radialCoeff, ite_eq_right hp.ne', hfg]
    rw [radial, smul_smul]
    simp only [radialCoeff, ite_eq_right hn]
    have he : ‖x‖ / g ‖x‖ * (g ‖x‖ / ‖x‖) = 1 := by field_simp
    rw [he, one_smul]

theorem expand_pos {a t : ℝ} (ha : 0 < a) (ht : 0 < t) : 0 < expand a t :=
  ht.trans_le (le_expand ha t)

@[simp] theorem expand_zero (a : ℝ) : expand a 0 = 0 := expand_eq (by norm_num)

def radialHomeomorph (k : ℕ) (a : ℝ) (ha : 0 < a) : Disk k ≃ₜ Disk k where
  toFun := radial (compress a ha)
  invFun := radial (expand a)
  left_inv := radial_comp (compress_zero ha) (fun _ ht => compress_pos ha ht) (expand_compress ha)
  right_inv := radial_comp (expand_zero a) (fun _ ht => expand_pos ha ht) (compress_expand ha)
  continuous_toFun := (radial_smooth (compress_smooth ha) (fun _ ht => compress_eq ha ht)).continuous
  continuous_invFun := (radial_smooth (expand_smooth a) (fun _ ht => expand_eq ht)).continuous

theorem fc_smul {k : ℕ} (c : ℝ) (x : Disk k) : fc (c • x) = c * fc x := by
  unfold fc
  split_ifs <;> simp

theorem radial_fc {k : ℕ} (f : ℝ → ℝ) (x : Disk k) :
    fc (radial f x) = radialCoeff f ‖x‖ * fc x := fc_smul _ _

end Poincare4D.H1.Handle.HNFC
