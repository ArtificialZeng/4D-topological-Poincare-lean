import B2SBirthProductDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
open Set Function
open scoped ContDiff Topology
namespace Poincare4D.B2S

/-- The polynomial argument of the transition, with the core edge at 1. -/
def literalProfile (a z : ℝ) : ℝ := (4*a^2-z)/(3*a^2)

def literalU (a t : ℝ) : ℝ := Real.smoothTransition (literalProfile a (t^2))

def literalV (R : ℝ) (y : BirthTrans) : ℝ :=
  Real.smoothTransition (literalProfile R (‖y‖^2))

theorem literalU_smooth (a : ℝ) : ContDiff ℝ ∞ (literalU a) := by
  unfold literalU literalProfile
  fun_prop

theorem literalV_smooth (R : ℝ) : ContDiff ℝ ∞ (literalV R) := by
  have hn : ContDiff ℝ ∞ (fun y : BirthTrans => ‖y‖^2) := contDiff_norm_sq ℝ
  unfold literalV literalProfile
  fun_prop

theorem literalU_range (a t : ℝ) : literalU a t ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem literalV_range (R : ℝ) (y : BirthTrans) : literalV R y ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem profile_core {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) (h : x ≤ a) :
    1 ≤ literalProfile a (x^2) := by
  rw [literalProfile, le_div_iff₀ (by positivity)]
  nlinarith [sq_le_sq' (by linarith) h]

private theorem profile_outer {a x : ℝ} (ha : 0 < a) (h : 2*a ≤ x) :
    literalProfile a (x^2) ≤ 0 := by
  unfold literalProfile
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  nlinarith [sq_le_sq' (show -x ≤ 2*a by linarith) h]

theorem literalU_core {a t : ℝ} (ha : 0 < a) (h : |t| ≤ a) : literalU a t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [← sq_abs t]
  exact profile_core ha (abs_nonneg _) h

theorem literalU_outer {a t : ℝ} (ha : 0 < a) (h : 2*a ≤ |t|) : literalU a t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  rw [← sq_abs t]
  exact profile_outer ha h

theorem literalV_core {R : ℝ} {y : BirthTrans} (hR : 0 < R) (h : ‖y‖ ≤ R) :
    literalV R y = 1 :=
  Real.smoothTransition.one_of_one_le (profile_core hR (norm_nonneg _) h)

theorem literalV_outer {R : ℝ} {y : BirthTrans} (hR : 0 < R) (h : 2*R ≤ ‖y‖) :
    literalV R y = 0 :=
  Real.smoothTransition.zero_of_nonpos (profile_outer hR h)

theorem literalU_deriv_zero_at_one {a t : ℝ} (h : literalU a t = 1) :
    deriv (literalU a) t = 0 := by
  apply IsLocalMax.deriv_eq_zero
  exact Filter.Eventually.of_forall (fun z => h ▸ (literalU_range a z).2)

theorem literalU_deriv_zero_at_zero {a t : ℝ} (h : literalU a t = 0) :
    deriv (literalU a) t = 0 := by
  apply IsLocalMin.deriv_eq_zero
  exact Filter.Eventually.of_forall (fun z => h ▸ (literalU_range a z).1)

theorem literalV_fderiv_zero_at_one {R : ℝ} {y : BirthTrans} (h : literalV R y = 1) :
    fderiv ℝ (literalV R) y = 0 := by
  apply IsLocalMax.fderiv_eq_zero
  exact Filter.Eventually.of_forall (fun z => h ▸ (literalV_range R z).2)

theorem literalU_deriv_formula (a t : ℝ) :
    deriv (literalU a) t =
      deriv Real.smoothTransition (literalProfile a (t^2)) * (-2*t/(3*a^2)) := by
  have hp : HasDerivAt (fun z : ℝ => literalProfile a (z^2)) (-2*t/(3*a^2)) t := by
    unfold literalProfile
    convert (((hasDerivAt_id t).pow 2).const_sub (4*a^2)).div_const (3*a^2) using 1
    all_goals first | rfl | simp [id]
  have hd := (Real.smoothTransition.contDiffAt (x := literalProfile a (t^2)) (n := 1)).differentiableAt one_ne_zero
  exact (hd.hasDerivAt.comp t hp).deriv

theorem literalU_deriv_nonpos {a t : ℝ} (ht : 0 ≤ t) : deriv (literalU a) t ≤ 0 := by
  rw [literalU_deriv_formula]
  have hd := (Real.smoothTransition.contDiffAt (n := 1)
    (x := literalProfile a (t^2))).differentiableAt one_ne_zero
  exact mul_nonpos_of_nonneg_of_nonpos
    (hd.hasDerivAt.nonneg_of_monotone Real.smoothTransition.monotone)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))

theorem literalU_deriv_nonneg {a t : ℝ} (ht : t ≤ 0) : 0 ≤ deriv (literalU a) t := by
  rw [literalU_deriv_formula]
  have hd := (Real.smoothTransition.contDiffAt (n := 1)
    (x := literalProfile a (t^2))).differentiableAt one_ne_zero
  exact mul_nonneg (hd.hasDerivAt.nonneg_of_monotone Real.smoothTransition.monotone)
    (div_nonneg (by linarith) (by positivity))

/-- Compactness at fixed R makes the derivative uniformly small at values near one. -/
theorem literalV_near_one (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℝ, 0 ≤ m ∧ m < 1 ∧ ∀ y : BirthTrans, ‖y‖ ≤ 2*R →
      m < literalV R y → ‖fderiv ℝ (literalV R) y‖ < ε := by
  let bad := Metric.closedBall (0 : BirthTrans) (2*R) ∩
    {y | ε ≤ ‖fderiv ℝ (literalV R) y‖}
  have hd : Continuous (fun y => ‖fderiv ℝ (literalV R) y‖) :=
    ((literalV_smooth R).continuous_fderiv (by simp)).norm
  have hc : IsCompact bad := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const hd)
  by_cases hn : bad.Nonempty
  · obtain ⟨z,hz,hm⟩ := hc.exists_isMaxOn hn (literalV_smooth R).continuous.continuousOn
    have hlt : literalV R z < 1 := by
      apply lt_of_le_of_ne (literalV_range R z).2
      intro h
      have hb := hz.2
      change ε ≤ ‖fderiv ℝ (literalV R) z‖ at hb
      rw [literalV_fderiv_zero_at_one h, norm_zero] at hb
      linarith
    refine ⟨literalV R z, (literalV_range R z).1, hlt, ?_⟩
    intro y hy hv
    by_contra! hy'
    exact (not_lt_of_ge (hm ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hy,hy'⟩)) hv
  · refine ⟨0, le_rfl, zero_lt_one, ?_⟩
    intro y hy _
    by_contra! hy'
    exact hn ⟨y, by simpa [Metric.mem_closedBall, dist_zero_right] using hy, hy'⟩

theorem transverseQ_abs_le (y : BirthTrans) : |transverseQ y| ≤ ‖y‖^2 := by
  rw [abs_le, EuclideanSpace.real_norm_sq_eq]
  rw [show (∑ i : Fin 4, y i ^ 2) = y 0^2 + y 1^2 + y 2^2 + y 3^2 by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change y 0^2 + (y 1^2 + (y 2^2 + y 3^2)) = _
    ring]
  unfold transverseQ
  constructor <;> linarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2), sq_nonneg (y 3)]

end Poincare4D.B2S
