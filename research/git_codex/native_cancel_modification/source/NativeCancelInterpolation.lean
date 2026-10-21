import NativeCancelModificationTarget

/-! Verbatim dimension-independent interpolation algebra from the pinned
reference CancelFunction.lean:14-222, under an owned namespace. -/
noncomputable section
set_option autoImplicit false
open Set Filter DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology
namespace Poincare4D.NativeCancelInterpolation
theorem deriv_nonpos_of_antitone {g : ℝ → ℝ} (hg : Antitone g) {t d : ℝ}
    (hd : HasDerivAt g d t) : d ≤ 0 := by
  exact hd.nonpos_of_antitone hg

theorem convex_lt_lower {a x y m : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx : a ≠ 0 → m < x)
    (hy : a ≠ 1 → m < y) : m < a * x + (1 - a) * y := by
  by_cases h0 : a = 0
  · subst h0; simpa using hy (by norm_num)
  by_cases h1 : a = 1
  · subst h1; simpa using hx (by norm_num)
  have hx' := hx h0
  have hy' := hy h1
  have ha0' : 0 < a := lt_of_le_of_ne ha0 (Ne.symm h0)
  have ha1' : 0 < 1 - a := sub_pos.2 (lt_of_le_of_ne ha1 h1)
  nlinarith [mul_pos ha0' (sub_pos.2 hx'), mul_pos ha1' (sub_pos.2 hy')]

theorem convex_lt_upper {a x y m : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx : a ≠ 0 → x < m)
    (hy : a ≠ 1 → y < m) : a * x + (1 - a) * y < m := by
  have := convex_lt_lower (a := a) (x := -x) (y := -y) (m := -m) ha0 ha1
    (fun h => by linarith [hx h]) (fun h => by linarith [hy h])
  linarith

namespace Interp

def lam (h t : ℝ) : ℝ := CancelModel.cut (h / 2) h t

variable {h : ℝ}

theorem contDiff_lam (h : ℝ) : ContDiff ℝ ∞ (lam h) := CancelModel.contDiff_cut _ _

theorem lam_nonneg (h t : ℝ) : 0 ≤ lam h t := CancelModel.cut_nonneg _ _ _

theorem lam_le_one (h t : ℝ) : lam h t ≤ 1 := CancelModel.cut_le_one _ _ _

theorem lam_eq_one (hh : 0 < h) {t : ℝ} (ht : t ≤ h / 2) : lam h t = 1 :=
  CancelModel.cut_eq_one (by linarith) ht

theorem lam_eq_zero (hh : 0 < h) {t : ℝ} (ht : h ≤ t) : lam h t = 0 :=
  CancelModel.cut_eq_zero (by linarith) ht

theorem lam_pos (hh : 0 < h) {t : ℝ} (ht : t < h) : 0 < lam h t :=
  CancelModel.cut_pos_of_lt (by linarith) ht

theorem lam_lt_one (hh : 0 < h) {t : ℝ} (ht : h / 2 < t) : lam h t < 1 := by
  refine lt_of_le_of_ne (lam_le_one h t) fun heq => ?_
  have := (CancelModel.cut_eq_one_iff (lo := h / 2) (hi := h) (t := t) (by linarith)).1 heq
  linarith

theorem lam_antitone (hh : 0 < h) : Antitone (lam h) := CancelModel.cut_antitone (by linarith)

theorem hasDerivAt_lam (h t : ℝ) : HasDerivAt (lam h) (deriv (lam h) t) t :=
  ((contDiff_lam h).differentiable (by simp) t).hasDerivAt

theorem deriv_lam_nonpos (hh : 0 < h) (t : ℝ) : deriv (lam h) t ≤ 0 :=
  deriv_nonpos_of_antitone (lam_antitone hh) (hasDerivAt_lam h t)

theorem deriv_lam_eq_zero_of_le_half (hh : 0 < h) {t : ℝ} (ht : t ≤ h / 2) :
    deriv (lam h) t = 0 := by
  apply IsLocalMax.deriv_eq_zero
  exact Eventually.of_forall fun s => by rw [lam_eq_one hh ht]; exact lam_le_one h s

theorem deriv_lam_eq_zero_of_le (hh : 0 < h) {t : ℝ} (ht : h ≤ t) : deriv (lam h) t = 0 := by
  apply IsLocalMin.deriv_eq_zero
  exact Eventually.of_forall fun s => by rw [lam_eq_zero hh ht]; exact lam_nonneg h s

def bridge (L h s t : ℝ) : ℝ := h + (L - 2 * h) * (t / (s + t))

def interpolation (L h s t : ℝ) : ℝ :=
  lam h t * t + (1 - lam h t) * (lam h s * (L - s) + (1 - lam h s) * bridge L h s t)

theorem bridge_mem {L h s t : ℝ} (hL : 2 * h ≤ L) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s + t) :
    h ≤ bridge L h s t ∧ bridge L h s t ≤ L - h := by
  have h1 : 0 ≤ t / (s + t) := div_nonneg ht hst.le
  have h2 : t / (s + t) ≤ 1 := (div_le_one hst).2 (by linarith)
  unfold bridge
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hL) h1, mul_nonneg (sub_nonneg.2 hL)
    (sub_nonneg.2 h2)]

theorem interpolation_of_le_half (hh : 0 < h) {L s t : ℝ} (ht : t ≤ h / 2) : interpolation L h s t = t := by
  simp [interpolation, lam_eq_one hh ht]

theorem interpolation_of_le_half_left (hh : 0 < h) {L s t : ℝ} (hs : s ≤ h / 2) (ht : h ≤ t) :
    interpolation L h s t = L - s := by
  simp [interpolation, lam_eq_one hh hs, lam_eq_zero hh ht]

theorem interpolation_pos (hh : 0 < h) {L s t : ℝ} (hL : 2 * h < L) (hs : 0 < s) (ht : 0 < t) :
    0 < interpolation L h s t := by
  have hst : 0 < s + t := by linarith
  obtain ⟨hB1, -⟩ := bridge_mem (L := L) hL.le hs.le ht.le hst
  unfold interpolation
  refine convex_lt_lower (lam_nonneg h t) (lam_le_one h t) (fun _ => ht) fun hne => ?_
  refine convex_lt_lower (lam_nonneg h s) (lam_le_one h s) (fun hne' => ?_) fun _ => by linarith
  have : s < h := by
    by_contra hc
    exact hne' (lam_eq_zero hh (not_lt.1 hc))
  linarith

theorem interpolation_lt (hh : 0 < h) {L s t : ℝ} (hL : 2 * h < L) (hs : 0 < s) (ht : 0 < t) :
    interpolation L h s t < L := by
  have hst : 0 < s + t := by linarith
  obtain ⟨-, hB2⟩ := bridge_mem (L := L) hL.le hs.le ht.le hst
  unfold interpolation
  refine convex_lt_upper (lam_nonneg h t) (lam_le_one h t) (fun hne => ?_) fun _ => ?_
  · have : t < h := by
      by_contra hc
      exact hne (lam_eq_zero hh (not_lt.1 hc))
    linarith
  · exact convex_lt_upper (lam_nonneg h s) (lam_le_one h s) (fun _ => by linarith)
      fun _ => by linarith

def interpolationLineDeriv (L h s t : ℝ) : ℝ :=
  deriv (lam h) t * ((lam h s * (L - s) + (1 - lam h s) * bridge L h s t) - t) - lam h t
    + (1 - lam h t) * (deriv (lam h) s * (L - s - bridge L h s t) - lam h s
        - (1 - lam h s) * ((L - 2 * h) / (s + t)))

theorem hasDerivAt_interpolation_line (L h s t : ℝ) :
    HasDerivAt (fun r => interpolation L h (s + r) (t - r)) (interpolationLineDeriv L h s t) 0 := by
  have hA : HasDerivAt (fun r : ℝ => t - r) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_sub t
  have hB : HasDerivAt (fun r : ℝ => s + r) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add s
  have hlt : HasDerivAt (fun r => lam h (t - r)) (-(deriv (lam h) t)) 0 := by
    have := HasDerivAt.comp_const_sub (f := lam h) t 0 (by rw [sub_zero]; exact hasDerivAt_lam h t)
    exact this
  have hls : HasDerivAt (fun r => lam h (s + r)) (deriv (lam h) s) 0 := by
    have := HasDerivAt.comp_const_add (f := lam h) s 0 (by rw [add_zero]; exact hasDerivAt_lam h s)
    exact this
  have hbr : HasDerivAt (fun r => bridge L h (s + r) (t - r)) ((L - 2 * h) * (-1 / (s + t))) 0 := by
    have heq : (fun r => bridge L h (s + r) (t - r)) =
        fun r => h + (L - 2 * h) * ((t - r) / (s + t)) := by
      funext r
      simp only [bridge]
      congr 2
      ring
    rw [heq]
    exact ((hA.div_const (s + t)).const_mul (L - 2 * h)).const_add h
  have hQ : HasDerivAt (fun r => lam h (s + r) * (L - (s + r)) + (1 - lam h (s + r)) *
      bridge L h (s + r) (t - r))
      (deriv (lam h) s * (L - (s + 0)) + lam h (s + 0) * (-1) +
        ((-(deriv (lam h) s)) * bridge L h (s + 0) (t - 0) +
          (1 - lam h (s + 0)) * ((L - 2 * h) * (-1 / (s + t))))) 0 :=
    (hls.mul (hB.const_sub L)).add ((hls.const_sub 1).mul hbr)
  have hmain := (hlt.mul hA).add ((hlt.const_sub 1).mul hQ)
  refine hmain.congr_deriv ?_
  simp only [add_zero, sub_zero]
  unfold interpolationLineDeriv
  ring

theorem interpolationLineDeriv_neg (hh : 0 < h) {L s t : ℝ} (hL : 2 * h < L) (hs : 0 < s) (ht : 0 < t)
    (hreg : h ≤ s ∨ h ≤ t) : interpolationLineDeriv L h s t < 0 := by
  have hst : 0 < s + t := by linarith
  obtain ⟨hB1, hB2⟩ := bridge_mem (L := L) hL.le hs.le ht.le hst
  have hc : 0 < (L - 2 * h) / (s + t) := div_pos (by linarith) hst
  unfold interpolationLineDeriv
  rcases le_or_gt t (h / 2) with ht1 | ht1
  · rw [lam_eq_one hh ht1, deriv_lam_eq_zero_of_le_half hh ht1]
    ring_nf
    norm_num
  rcases lt_or_ge t h with ht2 | ht2
  · have hs2 : h ≤ s := hreg.resolve_right (not_le.2 ht2)
    rw [lam_eq_zero hh hs2, deriv_lam_eq_zero_of_le hh hs2]
    have hl0 := lam_pos hh ht2
    have hl1 := lam_le_one h t
    have hd := deriv_lam_nonpos hh t
    have h1 : deriv (lam h) t * (bridge L h s t - t) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hd (by linarith)
    have h2 : 0 ≤ (1 - lam h t) * ((L - 2 * h) / (s + t)) :=
      mul_nonneg (sub_nonneg.2 hl1) hc.le
    nlinarith
  · rw [lam_eq_zero hh ht2, deriv_lam_eq_zero_of_le hh ht2]
    rcases le_or_gt h s with hs2 | hs2
    · rw [lam_eq_zero hh hs2, deriv_lam_eq_zero_of_le hh hs2]
      nlinarith
    · have hd := deriv_lam_nonpos hh s
      have h1 : deriv (lam h) s * (L - s - bridge L h s t) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hd (by linarith)
      have hl0 := lam_nonneg h s
      have hl1 := lam_le_one h s
      have h2 : 0 ≤ (1 - lam h s) * ((L - 2 * h) / (s + t)) :=
        mul_nonneg (sub_nonneg.2 hl1) hc.le
      rcases hl0.eq_or_lt with h0 | h0
      · rw [← h0] at h2 ⊢
        nlinarith
      · nlinarith

theorem contDiffAt_interpolation_pair (L h : ℝ) {p : ℝ × ℝ} (hp : p.1 + p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => interpolation L h p.1 p.2) p := by
  have hl : ∀ q : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ q p → ContDiffAt ℝ ∞ (fun x => lam h (q x)) p :=
    fun q hq => (contDiff_lam h).contDiffAt.comp p hq
  have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.1) p := contDiffAt_fst
  have h2 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.2) p := contDiffAt_snd
  have hbr : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => bridge L h p.1 p.2) p := by
    unfold bridge
    exact contDiffAt_const.add (contDiffAt_const.mul (h2.div (h1.add h2) hp))
  unfold interpolation
  exact ((hl _ h2).mul h2).add ((contDiffAt_const.sub (hl _ h2)).mul
    (((hl _ h1).mul (contDiffAt_const.sub h1)).add ((contDiffAt_const.sub (hl _ h1)).mul hbr)))

end Interp


end Poincare4D.NativeCancelInterpolation
