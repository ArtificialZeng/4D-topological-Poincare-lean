import PCJCutoff

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.ParentCollarLead
open ThreeStageSmoothAtlas

theorem pcj_profile_nonneg {lam : ℝ → ℝ} {δ L κ : ℝ}
    (hp : IsProfile lam δ L κ) (s : ℝ) : 0 ≤ lam s := by
  rcases le_or_gt s δ with hs | hs
  · rw [hp.2.1 s hs]
  · exact (hp.2.2.1 s hs).le

theorem pcj_kappa_nonneg {lam : ℝ → ℝ} {δ L κ : ℝ}
    (hp : IsProfile lam δ L κ) : 0 ≤ κ := (pcj_profile_nonneg hp 0).trans (hp.2.2.2.2 0)

theorem pcj_regDepth_le {lam : ℝ → ℝ} {δ L κ : ℝ}
    (hp : IsProfile lam δ L κ) (D : ℝ) (ζ : ℂ) :
    regDepth lam D ζ ≤ |D| + κ := by
  have hk := pcj_kappa_nonneg hp
  have hl0 := pcj_profile_nonneg hp ‖ζ‖
  have hl1 := hp.2.2.2.2 ‖ζ‖
  unfold regDepth
  apply Real.sqrt_le_iff.2
  constructor
  · positivity
  · nlinarith [sq_abs D, abs_nonneg D, mul_nonneg (abs_nonneg D) hk,
      mul_nonneg (sub_nonneg.mpr hl1) (add_nonneg hk hl0)]

/-- Smooth chart point with regularized depth, used only for base geometry. -/
def pcjRegPoint (lam : ℝ → ℝ) (q : ℂ × ℂ) : ℂ × ℂ :=
  (⟨q.1.re, -regDepth lam (-q.1.im) q.2⟩, q.2)

theorem pcj_cda_regPoint {lam : ℝ → ℝ} {δ L κ : ℝ} (hδ : 0 < δ)
    (hp : IsProfile lam δ L κ) {q : ℂ × ℂ} (hW : 0 < regDepth lam (-q.1.im) q.2) :
    ContDiffAt ℝ ∞ (pcjRegPoint lam) q := by
  exact (cda_complexMk contDiff_re_fst.contDiffAt (pcj_cda_regDepth hδ hp hW).neg).prodMk
    contDiff_snd.contDiffAt

theorem pcj_regPoint_mem {lam : ℝ → ℝ} {δ L κ : ℝ} (hp : IsProfile lam δ L κ)
    {j : Bool} {ρ η r : ℝ} (hη : 0 < η) (hr : 2 * η ≤ r) (hκ : κ ≤ η)
    {q : ℂ × ℂ} (hq : q ∈ jBoxR2 j δ ρ η) : pcjRegPoint lam q ∈ jSrc ρ r j := by
  refine ⟨lt_of_lt_of_le hq.1 (by linarith), ?_, hq.2.2.1⟩
  change |-regDepth lam (-q.1.im) q.2| < r
  rw [abs_neg, abs_of_nonneg (pcj_regDepth_nonneg _ _ _)]
  have hbound := pcj_regDepth_le hp (-q.1.im) q.2
  rw [abs_neg] at hbound
  linarith [hq.2.1]

end Poincare4D.ParentCollarLead
