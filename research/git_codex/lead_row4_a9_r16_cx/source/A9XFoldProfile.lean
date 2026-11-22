import GPLRow3InwardRoundingRead

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff

namespace Poincare4D.A9X
open Thm51Rows34

/-- Radius used by the terminal cap collar in the middle of its annulus. -/
def foldedRadius (r : ℝ) : ℝ := max r (7 / 4 - r)

def foldBump (r : ℝ) : ℝ :=
  Real.smoothTransition (32 * (r - 13 / 16)) *
    Real.smoothTransition (32 * (15 / 16 - r))

theorem foldBump_nonneg (r : ℝ) : 0 ≤ foldBump r :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem foldBump_le_one (r : ℝ) : foldBump r ≤ 1 := by
  unfold foldBump
  exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _)).trans (by rw [one_mul]; exact Real.smoothTransition.le_one _)

theorem foldBump_zero {r : ℝ} (h : r ≤ 13 / 16 ∨ 15 / 16 ≤ r) : foldBump r = 0 := by
  rcases h with h | h
  · rw [foldBump, Real.smoothTransition.zero_of_nonpos (by linarith : 32 * (r - 13 / 16) ≤ 0),
      zero_mul]
  · rw [foldBump, Real.smoothTransition.zero_of_nonpos (by linarith : 32 * (15 / 16 - r) ≤ 0),
      mul_zero]

theorem foldBump_one {r : ℝ} (hl : 27 / 32 ≤ r) (hr : r ≤ 29 / 32) : foldBump r = 1 := by
  rw [foldBump, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 32 * (r - 13 / 16)),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 32 * (15 / 16 - r)), one_mul]

/-- Move through the angular coordinate while flattening the radial minimum. -/
def unfoldRadius (t r : ℝ) : ℝ :=
  (1 - t * foldBump r) * foldedRadius r + (t * foldBump r) * (7 / 8)

def unfoldAngle (t r : ℝ) : ℝ := t * foldBump r * (r - 7 / 8)

theorem unfoldRadius_bounds {t r : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hr : r ∈ Icc (13 / 16 : ℝ) (15 / 16)) :
    unfoldRadius t r ∈ Icc (7 / 8 : ℝ) (15 / 16) := by
  have hq0 : 0 ≤ t * foldBump r := mul_nonneg ht.1 (foldBump_nonneg r)
  have hq1 : t * foldBump r ≤ 1 := (mul_le_mul_of_nonneg_right ht.2 (foldBump_nonneg r)).trans
    (by rw [one_mul]; exact foldBump_le_one r)
  have hr0 : 7 / 8 ≤ foldedRadius r := by
    by_cases h : 7 / 8 ≤ r
    · exact h.trans (le_max_left _ _)
    · exact (by linarith : (7 : ℝ) / 8 ≤ 7 / 4 - r).trans (le_max_right _ _)
  have hr1 : foldedRadius r ≤ 15 / 16 := by
    unfold foldedRadius
    exact max_le hr.2 (by linarith [hr.1])
  have hw : 0 ≤ 1 - t * foldBump r := sub_nonneg.mpr hq1
  constructor
  · unfold unfoldRadius
    nlinarith [mul_le_mul_of_nonneg_left hr0 hw]
  · unfold unfoldRadius
    nlinarith [mul_le_mul_of_nonneg_left hr1 hw]

theorem unfoldRadius_continuous : Continuous (fun p : ℝ × ℝ => unfoldRadius p.1 p.2) := by
  have hB : Continuous foldBump :=
    (Real.smoothTransition.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
      (Real.smoothTransition.continuous.comp (continuous_const.mul (continuous_const.sub continuous_id)))
  unfold unfoldRadius foldedRadius
  fun_prop

theorem unfoldAngle_continuous : Continuous (fun p : ℝ × ℝ => unfoldAngle p.1 p.2) := by
  have hB : Continuous foldBump :=
    (Real.smoothTransition.continuous.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
      (Real.smoothTransition.continuous.comp (continuous_const.mul (continuous_const.sub continuous_id)))
  unfold unfoldAngle
  fun_prop

def foldWindowRead (β : S1) (p : ℝ × ℝ) : ℂ × ℂ :=
  ((7 / 8 : ℝ) • (Circle.exp p.1 : ℂ), (β : ℂ) * (Circle.exp (p.2 - 7 / 8) : ℂ))

theorem foldWindowRead_smooth (β : S1) : ContDiff ℝ ∞ (foldWindowRead β) := by
  have hexp : ContDiff ℝ ∞ (fun x : ℝ => (Circle.exp x : ℂ)) := by
    simp only [Circle.coe_exp]
    exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  exact ((hexp.comp contDiff_fst).const_smul _).prodMk
    (contDiff_const.mul (hexp.comp (contDiff_snd.sub contDiff_const)))

private theorem circleDerivative (x : ℝ) :
    HasDerivAt (fun y : ℝ => (Circle.exp y : ℂ)) ((Circle.exp x : ℂ) * Complex.I) x := by
  simpa only [Circle.coe_exp, id, Function.comp_def, one_mul] using
    (((Complex.hasDerivAt_exp ((x : ℂ) * Complex.I)).comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).mul_const Complex.I)).comp_ofReal)

theorem foldWindowRead_rank (β : S1) (p : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (foldWindowRead β) p) := by
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  let v : ℂ := (7 / 8 : ℝ) • ((Circle.exp p.1 : ℂ) * Complex.I)
  let w : ℂ := (β : ℂ) * ((Circle.exp (p.2 - 7 / 8) : ℂ) * Complex.I)
  have h₁ : HasFDerivAt (fun q : ℝ × ℝ => (7 / 8 : ℝ) • (Circle.exp q.1 : ℂ))
      (A.smulRight v) p := by
    have h := ((circleDerivative p.1).const_smul (7 / 8 : ℝ)).hasFDerivAt.comp p A.hasFDerivAt
    convert h using 1 <;> rfl
  have h₂ : HasFDerivAt (fun q : ℝ × ℝ => (β : ℂ) * (Circle.exp (q.2 - 7 / 8) : ℂ))
      (B.smulRight w) p := by
    have hd : HasDerivAt (fun x : ℝ => (β : ℂ) * (Circle.exp (x - 7 / 8) : ℂ)) w p.2 := by
      have h := ((circleDerivative (p.2 - 7 / 8)).scomp p.2
        ((hasDerivAt_id p.2).sub_const (7 / 8))).const_mul (β : ℂ)
      simpa only [w, one_smul, id_eq, Function.comp_def] using h
    have h := hd.hasFDerivAt.comp p B.hasFDerivAt
    convert h using 1 <;> rfl
  have hD : fderiv ℝ (foldWindowRead β) p = (A.smulRight v).prod (B.smulRight w) :=
    (h₁.prodMk h₂).fderiv
  have hn (x : S1) : (x : ℂ) ≠ 0 := by
    exact norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp x.property]; exact one_ne_zero)
  have hv : v ≠ 0 := smul_ne_zero (by norm_num) (mul_ne_zero (hn _) Complex.I_ne_zero)
  have hw : w ≠ 0 := mul_ne_zero (hn β) (mul_ne_zero (hn _) Complex.I_ne_zero)
  rw [hD]
  apply (injective_iff_map_eq_zero _).mpr
  intro q hq
  have hq₁ : q.1 • v = 0 := congrArg Prod.fst hq
  have hq₂ : q.2 • w = 0 := congrArg Prod.snd hq
  exact Prod.ext ((smul_eq_zero.mp hq₁).resolve_right hv)
    ((smul_eq_zero.mp hq₂).resolve_right hw)

end Poincare4D.A9X
