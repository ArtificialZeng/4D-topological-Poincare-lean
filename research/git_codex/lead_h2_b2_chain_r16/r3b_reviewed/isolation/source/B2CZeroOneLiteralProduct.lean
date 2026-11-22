import B2SLiteralCutoffs

noncomputable section
open Set
open scoped ContDiff
namespace Poincare4D.B2S.ZeroOne

open Poincare4D.B2S

def transverseQ (y : BirthTrans) : ℝ := y 0^2+y 1^2+y 2^2+y 3^2

def transverseGradient (y : BirthTrans) : BirthTrans :=
  WithLp.toLp 2 (fun i => 2*y i)

def transverseD (y : BirthTrans) : BirthTrans →L[ℝ] ℝ :=
  InnerProductSpace.toDual ℝ BirthTrans (transverseGradient y)

theorem transverseGradient_norm (y : BirthTrans) : ‖transverseGradient y‖ = 2*‖y‖ := by
  have hs : ‖transverseGradient y‖^2 = 4*‖y‖^2 := by
    simp [EuclideanSpace.real_norm_sq_eq,transverseGradient,Fin.sum_univ_succ]
    ring
  nlinarith [norm_nonneg (transverseGradient y),norm_nonneg y]

theorem transverseD_norm (y : BirthTrans) : ‖transverseD y‖ = 2*‖y‖ := by
  simpa [transverseD] using transverseGradient_norm y

theorem transverseD_zero_iff (y : BirthTrans) : transverseD y = 0 ↔ y = 0 := by
  constructor
  · intro h
    have hn := transverseD_norm y
    rw [h,norm_zero] at hn
    exact norm_eq_zero.mp (by linarith)
  · rintro rfl
    have hg : transverseGradient (0 : BirthTrans) = 0 := by
      ext i
      simp [transverseGradient]
    simp [transverseD,hg]

theorem transverseD_apply (y z : BirthTrans) :
    transverseD y z = 2*y 0*z 0+2*y 1*z 1+2*y 2*z 2+2*y 3*z 3 := by
  simp [transverseD,InnerProductSpace.toDual_apply_apply,PiLp.inner_apply,
    transverseGradient,Fin.sum_univ_succ]
  ring

theorem hasFDerivAt_transverseQ (y : BirthTrans) : HasFDerivAt transverseQ (transverseD y) y := by
  have h0 : HasFDerivAt (fun z : BirthTrans => z 0) (EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 0) y :=
    (EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 0 : BirthTrans →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun z : BirthTrans => z 1) (EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 1) y :=
    (EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 1 : BirthTrans →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun z : BirthTrans => z 2) (EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 2) y :=
    (EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 2 : BirthTrans →L[ℝ] ℝ).hasFDerivAt
  have h3 : HasFDerivAt (fun z : BirthTrans => z 3) (EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 3) y :=
    (EuclideanSpace.proj (ι := Fin 4) (𝕜 := ℝ) 3 : BirthTrans →L[ℝ] ℝ).hasFDerivAt
  convert (((h0.pow 2).add (h1.pow 2)).add (h2.pow 2)).add (h3.pow 2) using 1
  all_goals first | rfl | (ext z; simp [transverseD_apply])

theorem transverseQ_abs_le (y : BirthTrans) : |transverseQ y| ≤ ‖y‖^2 := by
  rw [abs_of_nonneg (by unfold transverseQ; positivity),EuclideanSpace.real_norm_sq_eq]
  simp [transverseQ,Fin.sum_univ_succ] <;> linarith

def literalDefect (r : ℝ) (p : BirthSpace) : ℝ :=
  p.1^3-(1+3*r^2)*p.1+transverseQ p.2

def literalProductHeight (a R r : ℝ) (p : BirthSpace) : ℝ :=
  p.1+literalU a p.1*literalV R p.2*literalDefect r p

def literalAxialSlope (a R r : ℝ) (p : BirthSpace) : ℝ :=
  (1-literalU a p.1*literalV R p.2) +
    literalU a p.1*literalV R p.2*(3*p.1^2-3*r^2) +
    deriv (literalU a) p.1*literalV R p.2*literalDefect r p

def literalTransverseSlope (a R r : ℝ) (p : BirthSpace) : BirthTrans →L[ℝ] ℝ :=
  (literalU a p.1*literalV R p.2) • transverseD p.2 +
    (literalU a p.1*literalDefect r p) • fderiv ℝ (literalV R) p.2

def literalProductD (a R r : ℝ) (p : BirthSpace) : BirthSpace →L[ℝ] ℝ :=
  literalAxialSlope a R r p • ContinuousLinearMap.fst ℝ ℝ BirthTrans +
    (literalTransverseSlope a R r p).comp (ContinuousLinearMap.snd ℝ ℝ BirthTrans)

theorem hasFDerivAt_literalProductHeight (a R r : ℝ) (p : BirthSpace) :
    HasFDerivAt (literalProductHeight a R r) (literalProductD a R r p) p := by
  have ht : HasFDerivAt (fun z : BirthSpace => z.1)
      (ContinuousLinearMap.fst ℝ ℝ BirthTrans) p :=
    (ContinuousLinearMap.fst ℝ ℝ BirthTrans).hasFDerivAt
  have hy : HasFDerivAt (fun z : BirthSpace => z.2)
      (ContinuousLinearMap.snd ℝ ℝ BirthTrans) p :=
    (ContinuousLinearMap.snd ℝ ℝ BirthTrans).hasFDerivAt
  have hu := (((literalU_smooth a).differentiable (by simp) p.1).hasDerivAt.hasFDerivAt).comp p ht
  have hv := ((literalV_smooth R).differentiable (by simp) p.2).hasFDerivAt.comp p hy
  have hq := (hasFDerivAt_transverseQ p.2).comp p hy
  have hf := ht.add ((hu.mul hv).mul (((ht.pow 3).sub (ht.const_mul (1+3*r^2))).add hq))
  change HasFDerivAt (literalProductHeight a R r) _ p at hf
  convert hf using 1
  apply ContinuousLinearMap.ext
  intro w
  simp [literalProductD, literalAxialSlope, literalTransverseSlope, literalDefect]
  ring

theorem literalProduct_critical_iff (a R r : ℝ) (p : BirthSpace) :
    fderiv ℝ (literalProductHeight a R r) p = 0 ↔
      literalAxialSlope a R r p = 0 ∧ literalTransverseSlope a R r p = 0 := by
  rw [(hasFDerivAt_literalProductHeight a R r p).fderiv]
  constructor
  · intro h
    have hx := congrArg (fun L : BirthSpace →L[ℝ] ℝ => L (1,0)) h
    refine ⟨by simpa [literalProductD] using hx, ?_⟩
    ext y
    have hy := congrArg (fun L : BirthSpace →L[ℝ] ℝ => L (0,y)) h
    simpa [literalProductD] using hy
  · rintro ⟨hx,hy⟩
    simp [literalProductD,hx,hy]

private theorem transverseQ_box_bound {R : ℝ} {y : BirthTrans} (hy : ‖y‖ ≤ 2*R) :
    |transverseQ y| ≤ 4*R^2 :=
  (transverseQ_abs_le y).trans (by nlinarith [sq_le_sq' (by linarith [norm_nonneg y]) hy])

private theorem axial_cutoff_term_nonneg {a R r : ℝ} {p : BirthSpace}
    (ha' : a ≤ 1/4) (hsmall : 4*R^2 < a/4)
    (ht : a < |p.1|) (ht' : |p.1| < 2*a) (hy : ‖p.2‖ ≤ 2*R) :
    0 ≤ deriv (literalU a) p.1 * literalDefect r p := by
  have htbound := abs_lt.mp ht'
  have hts : p.1^2 ≤ (1/2 : ℝ)^2 := sq_le_sq' (by linarith [htbound.1])
    (by linarith [htbound.2])
  have hc : 3/4 ≤ 1+3*r^2-p.1^2 := by nlinarith [sq_nonneg r]
  have hq := abs_le.mp (transverseQ_box_bound hy)
  have hf : literalDefect r p = -(p.1*(1+3*r^2-p.1^2))+transverseQ p.2 := by
    unfold literalDefect
    ring
  by_cases h : 0 ≤ p.1
  · have htpos : a < p.1 := by simpa [abs_of_nonneg h] using ht
    have hm := mul_le_mul_of_nonneg_left hc h
    apply mul_nonneg_of_nonpos_of_nonpos (literalU_deriv_nonpos h)
    rw [hf]
    linarith [hq.2]
  · have hneg := le_of_not_ge h
    have htneg : a < -p.1 := by simpa [abs_of_nonpos hneg] using ht
    have hm := mul_le_mul_of_nonpos_left hc hneg
    apply mul_nonneg (literalU_deriv_nonneg hneg)
    rw [hf]
    linarith [hq.1]

/-- Axial positivity excludes the entire axial collar and both outer zero regions. -/
private theorem axial_critical_bounds {a R r : ℝ} {p : BirthSpace}
    (ha : 0 < a) (ha' : a ≤ 1/4) (hR : 0 < R) (hsmall : 4*R^2 < a/4)
    (hr : 0 < r) (hra : r < a) (hx : literalAxialSlope a R r p = 0) :
    |p.1| ≤ r ∧ ‖p.2‖ < 2*R ∧ 1 ≤ literalV R p.2*(1+3*r^2) := by
  have hu0 : literalU a p.1 ≠ 0 := by
    intro h
    simp [literalAxialSlope, h, literalU_deriv_zero_at_zero h] at hx
  have hv0 : literalV R p.2 ≠ 0 := by
    intro h
    simp [literalAxialSlope,h] at hx
  have hu := literalU_range a p.1
  have hv := literalV_range R p.2
  have hvt : 0 < literalV R p.2 := lt_of_le_of_ne hv.1 (Ne.symm hv0)
  have hbpos := mul_pos (lt_of_le_of_ne hu.1 (Ne.symm hu0)) hvt
  have hble : literalU a p.1*literalV R p.2 ≤ 1 := by
    calc
      literalU a p.1*literalV R p.2 ≤ 1*literalV R p.2 :=
        mul_le_mul_of_nonneg_right hu.2 hv.1
      _ ≤ 1 := by simpa using hv.2
  have houter : |p.1| < 2*a := lt_of_not_ge (fun h => hu0 (literalU_outer ha h))
  have hyouter : ‖p.2‖ < 2*R := lt_of_not_ge (fun h => hv0 (literalV_outer hR h))
  have htcore : |p.1| ≤ a := by
    by_contra! ht
    have hsq : r^2 < p.1^2 := by
      rw [← sq_abs p.1]
      exact sq_lt_sq' (by linarith [abs_nonneg p.1]) (hra.trans ht)
    have hprod := mul_pos hbpos (show 0 < 3*p.1^2-3*r^2 by linarith)
    have hterm := mul_nonneg (axial_cutoff_term_nonneg (r := r) ha' hsmall ht houter hyouter.le) hv.1
    unfold literalAxialSlope at hx
    rw [mul_right_comm (deriv (literalU a) p.1)] at hx
    linarith
  have hcore := literalU_core ha htcore
  simp only [literalAxialSlope,hcore,literalU_deriv_zero_at_one hcore,
    one_mul,zero_mul,add_zero] at hx
  refine ⟨?_,hyouter,?_⟩
  · by_contra! ht
    have hsq : r^2 < p.1^2 := by
      rw [← sq_abs p.1]
      exact sq_lt_sq' (by linarith [abs_nonneg p.1]) ht
    have hp := mul_pos hvt (show 0 < 3*p.1^2-3*r^2 by linarith)
    linarith [hv.2]
  · have hp : 0 ≤ literalV R p.2*(p.1^2) := mul_nonneg hv.1 (sq_nonneg _)
    nlinarith only [hx,hp]

private theorem literalDefect_bounded {a R r : ℝ} {p : BirthSpace}
    (ha' : a ≤ 1/4) (hsmall : 4*R^2 < a/4) (hr : 0 < r) (hra : r < a)
    (ht : |p.1| ≤ r) (hy : ‖p.2‖ ≤ 2*R) : |literalDefect r p| ≤ 2 := by
  have hq := transverseQ_box_bound hy
  have ht' : |p.1| ≤ 1/4 := ht.trans (hra.le.trans ha')
  have ht3 : |p.1|^3 ≤ (1/4 : ℝ)^3 := pow_le_pow_left₀ (abs_nonneg _) ht' _
  have hr2 : r^2 ≤ (1/4 : ℝ)^2 := sq_le_sq' (by linarith) (hra.le.trans ha')
  have hc : 1+3*r^2 ≤ 2 := by linarith
  have hc0 : 0 ≤ 1+3*r^2 := by positivity
  have hmul : (1+3*r^2)*|p.1| ≤ 2*(1/4) :=
    mul_le_mul hc ht' (abs_nonneg _) (by norm_num)
  calc
    |literalDefect r p| ≤ |p.1^3|+|(1+3*r^2)*p.1|+|transverseQ p.2| := by
      unfold literalDefect
      refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (p.1^3) (-((1+3*r^2)*p.1))
    _ ≤ 2 := by
      rw [abs_pow,abs_mul,abs_of_nonneg hc0]
      linarith

/-- The fixed transverse cutoff determines how small the birth radius has to be. -/
theorem exists_literalProduct_radius {a R : ℝ} (ha : 0 < a) (ha' : a ≤ 1/4)
    (hR : 0 < R) (hsmall : 4*R^2 < a/4) :
    ∃ r : ℝ, 0 < r ∧ r < a ∧
      ∀ p : BirthSpace, fderiv ℝ (literalProductHeight a R r) p = 0 ↔
        p = (r,0) ∨ p = (-r,0) := by
  obtain ⟨m,_,hm1,hm⟩ := literalV_near_one R (show 0 < R/2 by linarith)
  let r := min (a/2) ((1-m)/6)
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  have hra : r < a := (min_le_left _ _).trans_lt (by linarith)
  have hrδ : r ≤ (1-m)/6 := min_le_right _ _
  have hr1 : r ≤ 1 := by linarith
  have hr2 : r^2 ≤ r := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr1)]
  have hs : 1+3*r^2 ≤ 2 := by
    have hsq : r^2 ≤ (1/4 : ℝ)^2 := sq_le_sq' (by linarith) (hra.le.trans ha')
    linarith
  have hmprod : m*(1+3*r^2) < 1 := by
    have hmterm := mul_le_mul_of_nonneg_right hm1.le (show 0 ≤ 3*r^2 by positivity)
    nlinarith only [hmterm,hrδ,hm1,hr2]
  refine ⟨r,hr,hra,?_⟩
  intro p
  rw [literalProduct_critical_iff]
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨ht,hyouter,hvbound⟩ := axial_critical_bounds ha ha' hR hsmall hr hra hx
    have hu := literalU_core ha (ht.trans hra.le)
    have hv := literalV_range R p.2
    have hvm : m < literalV R p.2 := by
      by_contra! hvm
      have hp := mul_le_mul_of_nonneg_right hvm (show 0 ≤ 1+3*r^2 by positivity)
      linarith
    have hvhalf : 1/2 ≤ literalV R p.2 := by
      have hmul := mul_le_mul_of_nonneg_left hs hv.1
      linarith
    have hycore : ‖p.2‖ ≤ R := by
      by_contra! hyR
      have hd := hm p.2 hyouter.le hvm
      have hf := literalDefect_bounded ha' hsmall hr hra ht hyouter.le
      have he : literalV R p.2 • transverseD p.2 =
          -(literalDefect r p • fderiv ℝ (literalV R) p.2) :=
        eq_neg_of_add_eq_zero_left (by simpa [literalTransverseSlope,hu] using hy)
      have hn := congrArg norm he
      rw [norm_smul, norm_neg, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hv.1, transverseD_norm] at hn
      have hl : R ≤ literalV R p.2*(2*‖p.2‖) := by
        have hmul := mul_le_mul_of_nonneg_right hvhalf (show 0 ≤ 2*‖p.2‖ by positivity)
        linarith
      have hright : |literalDefect r p| *‖fderiv ℝ (literalV R) p.2‖ < R :=
        (mul_le_mul_of_nonneg_right hf (norm_nonneg _)).trans_lt (by linarith)
      linarith
    have hvone := literalV_core hR hycore
    have hy0 : p.2 = 0 := by
      apply (transverseD_zero_iff p.2).mp
      simpa [literalTransverseSlope,hu,hvone,literalV_fderiv_zero_at_one hvone] using hy
    have hx' : p.1^2 = r^2 := by
      have hz := literalU_deriv_zero_at_one hu
      simp [literalAxialSlope,hu,hvone,hz] at hx
      linarith
    have ht' : p.1 = r ∨ p.1 = -r := by
      have he : (p.1-r)*(p.1+r) = 0 := by nlinarith only [hx']
      rcases mul_eq_zero.mp he with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    exact ht'.imp (fun h => Prod.ext h hy0) (fun h => Prod.ext h hy0)
  · have hvone := literalV_core hR (show ‖(0 : BirthTrans)‖ ≤ R by simpa using hR.le)
    have hd := literalV_fderiv_zero_at_one hvone
    have hu := literalU_core ha (show |r| ≤ a by simpa [abs_of_pos hr] using hra.le)
    have hu' := literalU_core ha (show |-r| ≤ a by simpa [abs_of_pos hr] using hra.le)
    have hq := (transverseD_zero_iff (0 : BirthTrans)).mpr rfl
    rintro (rfl | rfl)
    · simp [literalAxialSlope,literalTransverseSlope,hu,hvone,hd,hq,literalU_deriv_zero_at_one hu]
    · simp [literalAxialSlope,literalTransverseSlope,hu',hvone,hd,hq,literalU_deriv_zero_at_one hu']

end Poincare4D.B2S.ZeroOne
