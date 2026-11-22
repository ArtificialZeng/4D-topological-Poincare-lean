import B7ABlockInclusionSmooth
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The smooth collar profile and the explicit real-model local inverses. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

open Set
open scoped ContDiff Manifold

namespace Poincare4D.B7SmoothChild

/-- The normal scale, defined on the whole real line. -/
def ρ (h lam t : ℝ) : ℝ :=
  lam + (1 - lam) * Real.smoothTransition ((t - h / 3) / (2 * h / 3))

variable {h lam t : ℝ}

theorem profile_bounds (hp : 0 < lam) (hl : lam < 1) (t : ℝ) :
    0 < lam ∧ lam ≤ ρ h lam t ∧ ρ h lam t ≤ 1 := by
  have hn := Real.smoothTransition.nonneg ((t - h / 3) / (2 * h / 3))
  have hu := Real.smoothTransition.le_one ((t - h / 3) / (2 * h / 3))
  have hm := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hl.le)
  exact ⟨hp, le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hl.le) hn),
    by unfold ρ; linarith⟩

theorem profile_pos (hp : 0 < lam) (hl : lam < 1) (t : ℝ) : 0 < ρ h lam t :=
  hp.trans_le (profile_bounds (h := h) hp hl t).2.1

theorem profile_lt_one (hh : 0 < h) (hl : lam < 1) (ht : t < h) :
    ρ h lam t < 1 := by
  have hd : 0 < 2 * h / 3 := by linarith
  have ht' : (t - h / 3) / (2 * h / 3) < 1 := (div_lt_iff₀ hd).2 (by linarith)
  have hm := mul_lt_mul_of_pos_left (Real.smoothTransition.lt_one_of_lt_one ht') (sub_pos.mpr hl)
  unfold ρ
  linarith

theorem profile_low (hh : 0 < h) (ht : t ≤ h / 3) : ρ h lam t = lam := by
  have hd : 0 ≤ 2 * h / 3 := by linarith
  rw [ρ, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hd),
    mul_zero, add_zero]

theorem profile_high (hh : 0 < h) (ht : h ≤ t) : ρ h lam t = 1 := by
  have hd : 0 < 2 * h / 3 := by linarith
  have ht' : 1 ≤ (t - h / 3) / (2 * h / 3) := (le_div_iff₀ hd).2 (by linarith)
  rw [ρ, Real.smoothTransition.one_of_one_le ht', mul_one, add_sub_cancel]

theorem profile_smooth (h lam : ℝ) : ContDiff ℝ ∞ (ρ h lam) :=
  contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))

/-- Normal scaling for any real readout of the base coordinate. -/
def radial (f : ℂ → ℝ) (p : ℂ × ℂ) : ℂ × ℂ := (p.1, f p.1 • p.2)

theorem radial_leftInverse {f : ℂ → ℝ} (hf : ∀ x, f x ≠ 0) :
    Function.LeftInverse (radial fun x => (f x)⁻¹) (radial f) := by
  intro p
  exact Prod.ext rfl (by simp only [radial, smul_smul, inv_mul_cancel₀ (hf p.1), one_smul])

theorem radial_rightInverse {f : ℂ → ℝ} (hf : ∀ x, f x ≠ 0) :
    Function.RightInverse (radial fun x => (f x)⁻¹) (radial f) := by
  intro p
  exact Prod.ext rfl (by simp only [radial, smul_smul, mul_inv_cancel₀ (hf p.1), one_smul])

theorem radial_smoothAt {f : ℂ → ℝ} {p : ℂ × ℂ} (hf : ContDiffAt ℝ ∞ f p.1) :
    ContDiffAt ℝ ∞ (radial f) p :=
  contDiffAt_fst.prodMk ((hf.comp p contDiffAt_fst).smul contDiffAt_snd)

/-- The collar map in the original complex collar coordinates. -/
def normal (h lam : ℝ) : ℂ × ℂ → ℂ × ℂ :=
  radial (fun x => ρ h lam x.im)

/-- Its explicit reciprocal map. -/
def reciprocal (h lam : ℝ) : ℂ × ℂ → ℂ × ℂ :=
  radial (fun x => (ρ h lam x.im)⁻¹)

theorem reciprocal_inverse (hp : 0 < lam) (hl : lam < 1) :
    Function.LeftInverse (reciprocal h lam) (normal h lam) ∧
      Function.RightInverse (reciprocal h lam) (normal h lam) :=
  ⟨radial_leftInverse (fun x => (profile_pos hp hl x.im).ne'),
    radial_rightInverse (fun x => (profile_pos hp hl x.im).ne')⟩

theorem normal_smooth (h lam : ℝ) : ContDiff ℝ ∞ (normal h lam) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    radial_smoothAt (((profile_smooth h lam).comp Complex.imCLM.contDiff).contDiffAt)

theorem reciprocal_smooth (hp : 0 < lam) (hl : lam < 1) : ContDiff ℝ ∞ (reciprocal h lam) :=
  contDiff_iff_contDiffAt.mpr fun p =>
    radial_smoothAt ((((profile_smooth h lam).comp Complex.imCLM.contDiff).contDiffAt
      (x := p.1)).inv (profile_pos hp hl p.1.im).ne')

theorem normal_rank (hp : 0 < lam) (hl : lam < 1) (p : ℂ × ℂ) :
    Function.Injective (fderiv ℝ (normal h lam) p) := by
  have hf := (normal_smooth h lam).differentiable (by simp) p
  have hg := (reciprocal_smooth (h := h) hp hl).differentiable (by simp) (normal h lam p)
  have he : reciprocal h lam ∘ normal h lam = id := funext (reciprocal_inverse hp hl).1
  have hc := fderiv_comp p hg hf
  rw [he, fderiv_id] at hc
  intro x y hxy
  have heval := congrArg (fderiv ℝ (reciprocal h lam) (normal h lam p)) hxy
  change ((fderiv ℝ (reciprocal h lam) (normal h lam p)).comp
    (fderiv ℝ (normal h lam) p)) x =
    ((fderiv ℝ (reciprocal h lam) (normal h lam p)).comp
      (fderiv ℝ (normal h lam) p)) y at heval
  rw [← hc] at heval
  exact heval

end Poincare4D.B7SmoothChild
