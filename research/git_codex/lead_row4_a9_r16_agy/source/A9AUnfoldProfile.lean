import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# A9AUnfoldProfile: C^∞ non-folding cap-collar radial profile `(unfoldR1, unfoldR2)` (T2, part 1)

Replaces the folded radial collar `1 - min (ρ - 3/4) (1 - ρ)` on `ρ ∈ [3/4, 7/8]` with an
explicit closed-form `C^∞` curve `(unfoldR1 ρ, unfoldR2 ρ)` in `[5/8, 1] × [1, 5/4]`.
It agrees identically with `(1, 1)` at `ρ = 3/4`, with `(ρ, 1)` for all `ρ ≥ 7/8`, and
satisfies `deriv unfoldR1 ρ ≠ 0 ∨ deriv unfoldR2 ρ ≠ 0` at EVERY `ρ : ℝ`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.A9A
open Set Topology
open scoped ContDiff

private def st (u : ℝ) : ℝ := Real.smoothTransition u

private theorem st_smooth : ContDiff ℝ ∞ st := Real.smoothTransition.contDiff
private theorem st_nonneg (u : ℝ) : 0 ≤ st u := Real.smoothTransition.nonneg u
private theorem st_le_one (u : ℝ) : st u ≤ 1 := Real.smoothTransition.le_one u
private theorem st_zero {u : ℝ} (h : u ≤ 0) : st u = 0 := Real.smoothTransition.zero_of_nonpos h
private theorem st_one {u : ℝ} (h : 1 ≤ u) : st u = 1 := Real.smoothTransition.one_of_one_le h

private def blend (u a b : ℝ) : ℝ := (1 - st u) * a + st u * b

private theorem blend_bounds {u a b lo hi : ℝ} (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi) :
    lo ≤ blend u a b ∧ blend u a b ≤ hi := by
  have h0 : 0 ≤ st u := st_nonneg u
  have h1 : 0 ≤ 1 - st u := sub_nonneg.mpr (st_le_one u)
  unfold blend
  constructor
  · calc lo = (1 - st u) * lo + st u * lo := by ring
      _ ≤ (1 - st u) * a + st u * b :=
        add_le_add (mul_le_mul_of_nonneg_left ha.1 h1) (mul_le_mul_of_nonneg_left hb.1 h0)
  · calc (1 - st u) * a + st u * b ≤ (1 - st u) * hi + st u * hi :=
        add_le_add (mul_le_mul_of_nonneg_left ha.2 h1) (mul_le_mul_of_nonneg_left hb.2 h0)
      _ = hi := by ring

/-- Normalized first-radius curve on `t = 8 * (ρ - 3/4)`:
`1` for `t ≤ 0`, slope `-1/2` on `[1/4, 1/2]`, and `3/4 + t/8` (`= ρ`) on `[3/4, ∞)`. -/
def unfoldX (t : ℝ) : ℝ :=
  blend (4 * t) 1 (blend (4 * t - 2) (7 / 8 - (1 / 2) * (t - 1 / 4)) (3 / 4 + t / 8))

/-- Normalized second-radius curve on `t = 8 * (ρ - 3/4)`:
slope `+1/2` on `(-∞, 1/4]`, slope `-1/4` on `[1/2, 3/4]`, and `1` on `[1, ∞)`. -/
def unfoldY (t : ℝ) : ℝ :=
  blend (4 * t - 1) (1 + (1 / 2) * t) (blend (4 * t - 3) (9 / 8 - (1 / 4) * (t - 1 / 2)) 1)

def unfoldR1 (ρ : ℝ) : ℝ := unfoldX (8 * (ρ - 3 / 4))
def unfoldR2 (ρ : ℝ) : ℝ := unfoldY (8 * (ρ - 3 / 4))

theorem unfoldX_smooth : ContDiff ℝ ∞ unfoldX := by
  unfold unfoldX blend
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => st (4 * t)) :=
    st_smooth.comp (contDiff_const.mul contDiff_id)
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => st (4 * t - 2)) :=
    st_smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have h3 : ContDiff ℝ ∞ (fun t : ℝ => (7 : ℝ) / 8 - (1 / 2) * (t - 1 / 4)) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have h4 : ContDiff ℝ ∞ (fun t : ℝ => (3 : ℝ) / 4 + t / 8) :=
    contDiff_const.add (contDiff_id.div_const 8)
  exact ((contDiff_const.sub h1).mul contDiff_const).add
    (h1.mul (((contDiff_const.sub h2).mul h3).add (h2.mul h4)))

theorem unfoldY_smooth : ContDiff ℝ ∞ unfoldY := by
  unfold unfoldY blend
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => st (4 * t - 1)) :=
    st_smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => st (4 * t - 3)) :=
    st_smooth.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have h3 : ContDiff ℝ ∞ (fun t : ℝ => (1 : ℝ) + (1 / 2) * t) :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  have h4 : ContDiff ℝ ∞ (fun t : ℝ => (9 : ℝ) / 8 - (1 / 4) * (t - 1 / 2)) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_id.sub contDiff_const))
  exact ((contDiff_const.sub h1).mul h3).add
    (h1.mul (((contDiff_const.sub h2).mul h4).add (h2.mul contDiff_const)))

theorem unfoldR1_smooth : ContDiff ℝ ∞ unfoldR1 :=
  unfoldX_smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

theorem unfoldR2_smooth : ContDiff ℝ ∞ unfoldR2 :=
  unfoldY_smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

private theorem unfoldX_le_zero {t : ℝ} (ht : t ≤ 0) : unfoldX t = 1 := by
  unfold unfoldX blend; rw [st_zero (by linarith)]; ring

private theorem unfoldX_q2 {t : ℝ} (h1 : 1 / 4 ≤ t) (h2 : t ≤ 1 / 2) :
    unfoldX t = 7 / 8 - (1 / 2) * (t - 1 / 4) := by
  unfold unfoldX blend; rw [st_one (by linarith), st_zero (by linarith)]; ring

private theorem unfoldX_ge_three_quarters {t : ℝ} (ht : 3 / 4 ≤ t) :
    unfoldX t = 3 / 4 + t / 8 := by
  unfold unfoldX blend; rw [st_one (by linarith), st_one (by linarith)]; ring

private theorem unfoldY_le_quarter {t : ℝ} (ht : t ≤ 1 / 4) :
    unfoldY t = 1 + (1 / 2) * t := by
  unfold unfoldY blend; rw [st_zero (by linarith)]; ring

private theorem unfoldY_q3 {t : ℝ} (h1 : 1 / 2 ≤ t) (h2 : t ≤ 3 / 4) :
    unfoldY t = 9 / 8 - (1 / 4) * (t - 1 / 2) := by
  unfold unfoldY blend; rw [st_one (by linarith), st_zero (by linarith)]; ring

private theorem unfoldY_ge_one {t : ℝ} (ht : 1 ≤ t) : unfoldY t = 1 := by
  unfold unfoldY blend; rw [st_one (by linarith), st_one (by linarith)]; ring

theorem unfoldR1_inner : unfoldR1 (3 / 4) = 1 := by
  unfold unfoldR1; rw [show (8 : ℝ) * (3 / 4 - 3 / 4) = 0 by norm_num, unfoldX_le_zero le_rfl]

theorem unfoldR2_inner : unfoldR2 (3 / 4) = 1 := by
  unfold unfoldR2; rw [show (8 : ℝ) * (3 / 4 - 3 / 4) = 0 by norm_num, unfoldY_le_quarter (by norm_num)]
  norm_num

theorem unfoldR1_outer {ρ : ℝ} (hρ : 7 / 8 ≤ ρ) : unfoldR1 ρ = ρ := by
  unfold unfoldR1; rw [unfoldX_ge_three_quarters (by linarith)]; ring

theorem unfoldR2_outer {ρ : ℝ} (hρ : 7 / 8 ≤ ρ) : unfoldR2 ρ = 1 := by
  unfold unfoldR2; exact unfoldY_ge_one (by linarith)

theorem unfoldR1_bounds {ρ : ℝ} (hlo : 3 / 4 ≤ ρ) (hhi : ρ ≤ 1) :
    5 / 8 ≤ unfoldR1 ρ ∧ unfoldR1 ρ ≤ 1 := by
  set t := 8 * (ρ - 3 / 4)
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht2 : t ≤ 2 := by dsimp [t]; linarith
  change 5 / 8 ≤ unfoldX t ∧ unfoldX t ≤ 1
  by_cases h1 : t ≤ 1 / 4
  · unfold unfoldX
    have hz : st (4 * t - 2) = 0 := st_zero (by linarith)
    have hinner : blend (4 * t - 2) (7 / 8 - (1 / 2) * (t - 1 / 4)) (3 / 4 + t / 8) =
        7 / 8 - (1 / 2) * (t - 1 / 4) := by unfold blend; rw [hz]; ring
    rw [hinner]
    exact blend_bounds ⟨by norm_num, le_rfl⟩ ⟨by linarith, by linarith⟩
  · push_neg at h1
    by_cases h2 : t ≤ 1 / 2
    · rw [unfoldX_q2 h1.le h2]; constructor <;> linarith
    · push_neg at h2
      by_cases h3 : t ≤ 3 / 4
      · unfold unfoldX
        have ho : st (4 * t) = 1 := st_one (by linarith)
        have houter : blend (4 * t) 1
            (blend (4 * t - 2) (7 / 8 - (1 / 2) * (t - 1 / 4)) (3 / 4 + t / 8)) =
            blend (4 * t - 2) (7 / 8 - (1 / 2) * (t - 1 / 4)) (3 / 4 + t / 8) := by
          unfold blend; rw [ho]; ring
        rw [houter]
        exact blend_bounds ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      · push_neg at h3
        rw [unfoldX_ge_three_quarters h3.le]; constructor <;> linarith

theorem unfoldR2_bounds {ρ : ℝ} (hlo : 3 / 4 ≤ ρ) :
    1 ≤ unfoldR2 ρ ∧ unfoldR2 ρ ≤ 5 / 4 := by
  set t := 8 * (ρ - 3 / 4)
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  change 1 ≤ unfoldY t ∧ unfoldY t ≤ 5 / 4
  by_cases h1 : t ≤ 1 / 4
  · rw [unfoldY_le_quarter h1]; constructor <;> linarith
  · push_neg at h1
    by_cases h2 : t ≤ 1 / 2
    · unfold unfoldY
      have hz : st (4 * t - 3) = 0 := st_zero (by linarith)
      have hinner : blend (4 * t - 3) (9 / 8 - (1 / 4) * (t - 1 / 2)) 1 =
          9 / 8 - (1 / 4) * (t - 1 / 2) := by unfold blend; rw [hz]; ring
      rw [hinner]
      exact blend_bounds ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    · push_neg at h2
      by_cases h3 : t ≤ 3 / 4
      · rw [unfoldY_q3 h2.le h3]; constructor <;> linarith
      · push_neg at h3
        by_cases h4 : t ≤ 1
        · unfold unfoldY
          have ho : st (4 * t - 1) = 1 := st_one (by linarith)
          have houter : blend (4 * t - 1) (1 + (1 / 2) * t)
              (blend (4 * t - 3) (9 / 8 - (1 / 4) * (t - 1 / 2)) 1) =
              blend (4 * t - 3) (9 / 8 - (1 / 4) * (t - 1 / 2)) 1 := by
            unfold blend; rw [ho]; ring
          rw [houter]
          exact blend_bounds ⟨by linarith, by linarith⟩ ⟨le_rfl, by norm_num⟩
        · push_neg at h4
          rw [unfoldY_ge_one h4.le]; norm_num

theorem deriv_eq_of_eqOn {f g : ℝ → ℝ} {S : Set ℝ} {x c : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : HasDerivAt g c x) (hx : x ∈ S)
    (hu : UniqueDiffWithinAt ℝ S x) (heq : EqOn f g S) : deriv f x = c := by
  have h1 : HasDerivWithinAt f (deriv f x) S x := hf.hasDerivAt.hasDerivWithinAt
  have h2 : HasDerivWithinAt f c S x := hg.hasDerivWithinAt.congr heq (heq hx)
  exact (h1.derivWithin hu).symm.trans (h2.derivWithin hu)

theorem unfoldXY_deriv_ne_zero (t : ℝ) : deriv unfoldX t ≠ 0 ∨ deriv unfoldY t ≠ 0 := by
  have hXd : DifferentiableAt ℝ unfoldX t := unfoldX_smooth.differentiable (by simp) t
  have hYd : DifferentiableAt ℝ unfoldY t := unfoldY_smooth.differentiable (by simp) t
  by_cases h1 : t ≤ 1 / 4
  · right
    have hg : HasDerivAt (fun u : ℝ => (1 : ℝ) + (1 / 2) * u) (1 / 2) t := by
      have h := ((hasDerivAt_id t).const_mul (1 / 2 : ℝ)).const_add (1 : ℝ)
      rwa [mul_one] at h
    have hd := deriv_eq_of_eqOn hYd hg (mem_Iic.mpr h1) (uniqueDiffOn_Iic (1 / 4 : ℝ) t h1)
      (fun u hu => unfoldY_le_quarter hu)
    rw [hd]; norm_num
  · have h1' : 1 / 4 < t := lt_of_not_ge h1
    by_cases h2 : t ≤ 1 / 2
    · left
      have hg : HasDerivAt (fun u : ℝ => (7 : ℝ) / 8 - (1 / 2) * (u - 1 / 4)) (-(1 / 2)) t := by
        have h := (((hasDerivAt_id t).sub_const (1 / 4 : ℝ)).const_mul (1 / 2 : ℝ)).const_sub ((7 : ℝ) / 8)
        rwa [mul_one] at h
      have hmem : t ∈ Icc (1 / 4 : ℝ) (1 / 2) := ⟨h1'.le, h2⟩
      have hd := deriv_eq_of_eqOn hXd hg hmem
        (uniqueDiffOn_Icc (by norm_num : (1 / 4 : ℝ) < 1 / 2) t hmem)
        (fun u hu => unfoldX_q2 hu.1 hu.2)
      rw [hd]; norm_num
    · have h2' : 1 / 2 < t := lt_of_not_ge h2
      by_cases h3 : t ≤ 3 / 4
      · right
        have hg : HasDerivAt (fun u : ℝ => (9 : ℝ) / 8 - (1 / 4) * (u - 1 / 2)) (-(1 / 4)) t := by
          have h := (((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).const_mul (1 / 4 : ℝ)).const_sub ((9 : ℝ) / 8)
          rwa [mul_one] at h
        have hmem : t ∈ Icc (1 / 2 : ℝ) (3 / 4) := ⟨h2'.le, h3⟩
        have hd := deriv_eq_of_eqOn hYd hg hmem
          (uniqueDiffOn_Icc (by norm_num : (1 / 2 : ℝ) < 3 / 4) t hmem)
          (fun u hu => unfoldY_q3 hu.1 hu.2)
        rw [hd]; norm_num
      · have h3' : 3 / 4 < t := lt_of_not_ge h3
        left
        have hg : HasDerivAt (fun u : ℝ => (3 : ℝ) / 4 + u / 8) (1 / 8) t :=
          ((hasDerivAt_id t).div_const 8).const_add ((3 : ℝ) / 4)
        have hd := deriv_eq_of_eqOn hXd hg (mem_Ici.mpr h3'.le)
          (uniqueDiffOn_Ici (3 / 4 : ℝ) t h3'.le) (fun u hu => unfoldX_ge_three_quarters hu)
        rw [hd]; norm_num

theorem unfoldR12_deriv_ne_zero (ρ : ℝ) : deriv unfoldR1 ρ ≠ 0 ∨ deriv unfoldR2 ρ ≠ 0 := by
  have ha : HasDerivAt (fun x : ℝ => (8 : ℝ) * (x - 3 / 4)) 8 ρ := by
    simpa using ((hasDerivAt_id ρ).sub_const (3 / 4 : ℝ)).const_mul 8
  have h1 : deriv unfoldR1 ρ = deriv unfoldX (8 * (ρ - 3 / 4)) * 8 :=
    ((unfoldX_smooth.differentiable (by simp) _).hasDerivAt.comp ρ ha).deriv
  have h2 : deriv unfoldR2 ρ = deriv unfoldY (8 * (ρ - 3 / 4)) * 8 :=
    ((unfoldY_smooth.differentiable (by simp) _).hasDerivAt.comp ρ ha).deriv
  rw [h1, h2]
  rcases unfoldXY_deriv_ne_zero (8 * (ρ - 3 / 4)) with h | h
  · exact Or.inl (mul_ne_zero h (by norm_num))
  · exact Or.inr (mul_ne_zero h (by norm_num))

end Poincare4D.A9A
