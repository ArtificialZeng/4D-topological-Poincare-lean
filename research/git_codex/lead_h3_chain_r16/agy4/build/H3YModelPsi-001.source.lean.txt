import H3YModelSvK

/-! # H3YModelPsi — Minkowski gauge `mu` and star homeomorphism `psi : ℂ ≃ₜ ℂ` (MODEL)
Self-contained planar geometry used ONLY for the T2 B-active MODEL inhabitant
(`bActiveModelPackageR5F`). Maps `‖z‖ = 2*r0` onto the boundary of the upper half-disk
`H = {z | ‖z‖ ≤ 1 ∧ 0 ≤ z.im}` and `‖z‖ ≤ r0` onto `mu (p - c0) ≤ 1/2`. -/
noncomputable section
set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

open Poincare4D.H3Y
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree)

def unaryTree : LevelTree where
  width _ := 1
  width_zero := rfl
  kinkCount _ _ := 1
  sign _ _ _ := true
  children _ :=
    { toFun := fun _ => ⟨0, 0⟩
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun ⟨_, _⟩ => Sigma.ext (Subsingleton.elim _ _) (heq_of_eq (Subsingleton.elim _ _)) }

def r0 : ℝ := rootR unaryTree
theorem r0_pos : 0 < r0 := rootR_pos unaryTree

def rModel : ℝ := 1 / 16
theorem rModel_ok : 0 < rModel ∧ rModel < GlobalSelfPlumbing.normalRadius := by
  unfold rModel GlobalSelfPlumbing.normalRadius; constructor <;> norm_num

def c0 : ℂ := ⟨0, 1 / 2⟩

def mu (w : ℂ) : ℝ :=
  max (-2 * w.im) ((2 / 3 : ℝ) * (w.im + Real.sqrt (w.im ^ 2 + 3 * (w.re ^ 2 + w.im ^ 2))))

theorem continuous_mu : Continuous mu :=
  (continuous_const.mul Complex.continuous_im).max
    (continuous_const.mul (Complex.continuous_im.add
      (Real.continuous_sqrt.comp ((Complex.continuous_im.pow 2).add
        (continuous_const.mul ((Complex.continuous_re.pow 2).add (Complex.continuous_im.pow 2)))))))

theorem mu_nonneg (w : ℂ) : 0 ≤ mu w := by
  apply le_max_of_le_right
  have hsq : |w.im| ≤ Real.sqrt (w.im ^ 2 + 3 * (w.re ^ 2 + w.im ^ 2)) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.re, sq_nonneg w.im])
  linarith [neg_le_abs w.im]

theorem mu_zero : mu 0 = 0 := by simp [mu]

theorem mu_smul {t : ℝ} (ht : 0 ≤ t) (w : ℂ) : mu ((t : ℂ) * w) = t * mu w := by
  have h1 : ((t : ℂ) * w).re = t * w.re := by simp
  have h2 : ((t : ℂ) * w).im = t * w.im := by simp
  have hrad : (t * w.im) ^ 2 + 3 * ((t * w.re) ^ 2 + (t * w.im) ^ 2) =
      t ^ 2 * (w.im ^ 2 + 3 * (w.re ^ 2 + w.im ^ 2)) := by ring
  unfold mu; rw [h1, h2, hrad, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht, mul_max_of_nonneg _ _ ht]
  congr 1 <;> ring

theorem mu_ge_norm (w : ℂ) : (2 / 3 : ℝ) * ‖w‖ ≤ mu w := by
  have hnorm : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have him : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  set R := Real.sqrt (w.im ^ 2 + 3 * (w.re ^ 2 + w.im ^ 2))
  have hR2 : R ≤ 2 * ‖w‖ := by
    rw [← Real.sqrt_sq (by linarith [norm_nonneg w] : 0 ≤ 2 * ‖w‖)]
    exact Real.sqrt_le_sqrt (by linarith [hnorm, sq_nonneg w.re])
  have hdiff : (R + w.im) * (R - w.im) = 3 * ‖w‖ ^ 2 := by
    have hsq : R ^ 2 = w.im ^ 2 + 3 * (w.re ^ 2 + w.im ^ 2) :=
      Real.sq_sqrt (by linarith [sq_nonneg w.re, sq_nonneg w.im])
    linear_combination hsq + 3 * hnorm
  have hsub : R - w.im ≤ 3 * ‖w‖ := by linarith [neg_le_of_abs_le him]
  have hpos : 0 ≤ R + w.im := by
    have hsq : |w.im| ≤ R := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg w.re, sq_nonneg w.im])
    linarith [neg_le_abs w.im]
  have hmain : ‖w‖ ≤ R + w.im := by
    by_cases hw : ‖w‖ = 0
    · rw [hw]; exact hpos
    · have hwp : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
      have h1 : (R + w.im) * (R - w.im) ≤ (R + w.im) * (3 * ‖w‖) := mul_le_mul_of_nonneg_left hsub hpos
      have h2 : ‖w‖ * (3 * ‖w‖) ≤ (R + w.im) * (3 * ‖w‖) := by linarith [hdiff]
      exact le_of_mul_le_mul_right h2 (by linarith)
  exact le_max_of_le_right (by linarith)

theorem mu_le_two_norm (w : ℂ) : mu w ≤ 2 * ‖w‖ := by
  have hnorm : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have him : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  have hR2 : Real.sqrt (w.im ^ 2 + 3 * (w.re ^ 2 + w.im ^ 2)) ≤ 2 * ‖w‖ := by
    rw [← Real.sqrt_sq (by linarith [norm_nonneg w] : 0 ≤ 2 * ‖w‖)]
    exact Real.sqrt_le_sqrt (by linarith [hnorm, sq_nonneg w.re])
  exact max_le (by linarith [neg_le_of_abs_le him]) (by linarith [le_of_abs_le him])

theorem mu_pos_of_ne_zero {w : ℂ} (hw : w ≠ 0) : 0 < mu w :=
  lt_of_lt_of_le (by have := norm_pos_iff.mpr hw; positivity) (mu_ge_norm w)

theorem mu_le_iff_halfDisk (w : ℂ) :
    mu w ≤ 1 ↔ 0 ≤ (w + c0).im ∧ (w + c0).re ^ 2 + (w + c0).im ^ 2 ≤ 1 := by
  have hre : (w + c0).re = w.re := by simp [c0]
  have him : (w + c0).im = w.im + 1 / 2 := by simp [c0]
  rw [hre, him]; unfold mu; rw [max_le_iff]
  have hnn_rad : 0 ≤ w.im ^ 2 + 3 * (w.re ^ 2 + w.im ^ 2) := by linarith [sq_nonneg w.re, sq_nonneg w.im]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨by linarith, ?_⟩
    have hsq : Real.sqrt (w.im ^ 2 + 3 * (w.re ^ 2 + w.im ^ 2)) ≤ 3 / 2 - w.im := by linarith
    have h3 := sq_le_sq' (by linarith [Real.sqrt_nonneg (w.im ^ 2 + 3 * (w.re ^ 2 + w.im ^ 2))]) hsq
    rw [Real.sq_sqrt hnn_rad] at h3; linarith
  · rintro ⟨h1, h2⟩; refine ⟨by linarith, ?_⟩
    have hw_le : w.im ≤ 1 / 2 := by
      have hs := sq_nonneg (w.im - 1 / 2)
      linarith [sq_nonneg w.re]
    have hsq : Real.sqrt (w.im ^ 2 + 3 * (w.re ^ 2 + w.im ^ 2)) ≤ 3 / 2 - w.im := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 3 / 2 - w.im)]; exact Real.sqrt_le_sqrt (by linarith)
    linarith

theorem mu_lt_iff_halfDisk (w : ℂ) :
    mu w < 1 ↔ 0 < (w + c0).im ∧ (w + c0).re ^ 2 + (w + c0).im ^ 2 < 1 := by
  have hre : (w + c0).re = w.re := by simp [c0]
  have him : (w + c0).im = w.im + 1 / 2 := by simp [c0]
  rw [hre, him]; unfold mu; rw [max_lt_iff]
  have hnn_rad : 0 ≤ w.im ^ 2 + 3 * (w.re ^ 2 + w.im ^ 2) := by linarith [sq_nonneg w.re, sq_nonneg w.im]
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨by linarith, ?_⟩
    have hsq : Real.sqrt (w.im ^ 2 + 3 * (w.re ^ 2 + w.im ^ 2)) < 3 / 2 - w.im := by linarith
    have hlt := sq_lt_sq' (by linarith [Real.sqrt_nonneg (w.im ^ 2 + 3 * (w.re ^ 2 + w.im ^ 2))]) hsq
    rw [Real.sq_sqrt hnn_rad] at hlt; linarith
  · rintro ⟨h1, h2⟩; refine ⟨by linarith, ?_⟩
    have hw_le : w.im < 1 / 2 := by
      have hs := sq_nonneg (w.im - 1 / 2)
      linarith [sq_nonneg w.re]
    have hsq : Real.sqrt (w.im ^ 2 + 3 * (w.re ^ 2 + w.im ^ 2)) < 3 / 2 - w.im := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 3 / 2 - w.im)]; exact Real.sqrt_lt_sqrt hnn_rad (by linarith)
    linarith

theorem mu_le_half_bounds {p : ℂ} (h : mu (p - c0) ≤ 1 / 2) :
    1 / 4 ≤ p.im ∧ p.re ^ 2 + p.im ^ 2 ≤ 9 / 16 := by
  have h2 : mu ((2 : ℝ) * (p - c0)) ≤ 1 := by rw [mu_smul (by norm_num)]; linarith
  obtain ⟨h1, hsq⟩ := (mu_le_iff_halfDisk _).mp h2
  have hre : ((2 : ℝ) * (p - c0) + c0).re = 2 * p.re := by simp [c0]
  have him : ((2 : ℝ) * (p - c0) + c0).im = 2 * p.im - 1 / 2 := by simp [c0]; ring
  rw [him] at h1; rw [hre, him] at hsq
  refine ⟨by linarith, ?_⟩
  have hnorm : 4 * p.re ^ 2 + 4 * p.im ^ 2 - 2 * p.im + 1 / 4 ≤ 1 := by linarith
  have hpm : p.im ≤ 3 / 4 := by
    have hs := sq_nonneg (2 * p.im - 3 / 2)
    linarith [sq_nonneg (2 * p.re)]
  linarith

def psiFun (z : ℂ) : ℂ :=
  if z = 0 then c0 else c0 + (((‖z‖ / (2 * r0 * mu z) : ℝ) : ℂ) * z)

def psiInv (p : ℂ) : ℂ :=
  let w := p - c0
  if w = 0 then 0 else (((2 * r0 * mu w / ‖w‖ : ℝ) : ℂ) * w)

theorem psiFun_mu (z : ℂ) : mu (psiFun z - c0) = ‖z‖ / (2 * r0) := by
  by_cases hz : z = 0
  · simp [psiFun, hz, mu_zero]
  · simp only [psiFun, hz, ↓reduceIte, add_sub_cancel_left]
    have hmu := mu_pos_of_ne_zero hz
    have ht : 0 ≤ ‖z‖ / (2 * r0 * mu z) := div_nonneg (norm_nonneg z) (by positivity [r0_pos])
    rw [mu_smul ht]; field_simp [r0_pos.ne', hmu.ne']

theorem psiInv_norm (p : ℂ) : ‖psiInv p‖ = 2 * r0 * mu (p - c0) := by
  by_cases hw : p - c0 = 0
  · simp [psiInv, hw, mu_zero]
  · simp only [psiInv, hw, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hn : 0 < ‖p - c0‖ := norm_pos_iff.mpr hw
    have ht : 0 ≤ 2 * r0 * mu (p - c0) / ‖p - c0‖ := div_nonneg (by positivity [r0_pos, mu_nonneg (p - c0)]) hn.le
    rw [abs_of_nonneg ht, div_mul_cancel₀ _ hn.ne']

theorem psi_left_inv (z : ℂ) : psiInv (psiFun z) = z := by
  by_cases hz : z = 0
  · simp [psiFun, psiInv, hz]
  · have hmu := mu_pos_of_ne_zero hz; have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have ht : 0 < ‖z‖ / (2 * r0 * mu z) := div_pos hn (by positivity [r0_pos])
    have hw : psiFun z - c0 ≠ 0 := by
      simp only [psiFun, hz, ↓reduceIte, add_sub_cancel_left]; exact mul_ne_zero (by exact_mod_cast ht.ne') hz
    simp only [psiInv, hw, ↓reduceIte, psiFun_mu]
    simp only [psiFun, hz, ↓reduceIte, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    rw [← mul_assoc]; norm_cast
    have : 2 * r0 * (‖z‖ / (2 * r0)) / (‖z‖ / (2 * r0 * mu z) * ‖z‖) * (‖z‖ / (2 * r0 * mu z)) = 1 := by
      field_simp [r0_pos.ne', hmu.ne', hn.ne']
    rw [this]; simp

theorem psi_right_inv (p : ℂ) : psiFun (psiInv p) = p := by
  by_cases hw : p - c0 = 0
  · have hp : p = c0 := sub_eq_zero.mp hw; simp [psiFun, psiInv, hp]
  · have hmu := mu_pos_of_ne_zero hw; have hn : 0 < ‖p - c0‖ := norm_pos_iff.mpr hw
    have ht : 0 < 2 * r0 * mu (p - c0) / ‖p - c0‖ := div_pos (by positivity [r0_pos]) hn
    have hinv : psiInv p ≠ 0 := by simp only [psiInv, hw, ↓reduceIte]; exact mul_ne_zero (by exact_mod_cast ht.ne') hw
    simp only [psiFun, hinv, ↓reduceIte, psiInv_norm]; simp only [psiInv, hw, ↓reduceIte, mu_smul ht.le]
    rw [← mul_assoc]; norm_cast
    have : 2 * r0 * mu (p - c0) / (2 * r0 * (2 * r0 * mu (p - c0) / ‖p - c0‖ * mu (p - c0))) *
        (2 * r0 * mu (p - c0) / ‖p - c0‖) = 1 := by field_simp [r0_pos.ne', hmu.ne', hn.ne']
    rw [this]; simp

theorem continuous_psiFun : Continuous psiFun := by
  rw [continuous_iff_continuousAt]; intro z
  by_cases hz : z = 0
  · subst hz; rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε * (4 * r0 / 3), by positivity [r0_pos], fun y hy => ?_⟩
    rw [dist_zero_right] at hy; have hpsi0 : psiFun 0 = c0 := by simp [psiFun]
    rw [dist_eq_norm, hpsi0]
    by_cases hy0 : y = 0
    · simp [psiFun, hy0, hε]
    · simp only [psiFun, hy0, ↓reduceIte, add_sub_cancel_left, norm_mul, Complex.norm_real]
      have hmu := mu_pos_of_ne_zero hy0; have hge := mu_ge_norm y
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg y) (by positivity [r0_pos]))]
      have hbd : ‖y‖ / (2 * r0 * mu y) * ‖y‖ ≤ 3 / (4 * r0) * ‖y‖ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity [r0_pos])]
        have hstep : 3 / (4 * r0) * ‖y‖ * (2 * r0 * mu y) = (3 / 2) * ‖y‖ * mu y := by field_simp [r0_pos.ne']; ring
        rw [hstep]
        have hmul := mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ (3 / 2 : ℝ) * ‖y‖)
        linarith
      have h1 : 3 / (4 * r0) * ‖y‖ < 3 / (4 * r0) * (ε * (4 * r0 / 3)) :=
        mul_lt_mul_of_pos_left hy (by positivity [r0_pos])
      have h2 : 3 / (4 * r0) * (ε * (4 * r0 / 3)) = ε := by field_simp [r0_pos.ne']
      linarith
  · have hEq : psiFun =ᶠ[nhds z] fun y => c0 + (((‖y‖ / (2 * r0 * mu y) : ℝ) : ℂ) * y) := by
      filter_upwards [isOpen_ne.mem_nhds hz] with y hy; simp [psiFun, hy]
    exact ContinuousAt.congr (continuousAt_const.add ((Complex.continuous_ofReal.continuousAt.comp
      (continuous_norm.continuousAt.div (continuousAt_const.mul continuous_mu.continuousAt)
        (by positivity [r0_pos, mu_pos_of_ne_zero hz] : 2 * r0 * mu z ≠ 0))).mul continuousAt_id)) hEq.symm

theorem continuous_psiInv : Continuous psiInv := by
  rw [continuous_iff_continuousAt]; intro p
  by_cases hw : p - c0 = 0
  · have hp : p = c0 := sub_eq_zero.mp hw; subst hp
    rw [Metric.continuousAt_iff]; intro ε hε
    refine ⟨ε / (4 * r0), by positivity [r0_pos], fun q hq => ?_⟩
    rw [dist_eq_norm] at hq; have hinv0 : psiInv c0 = 0 := by simp [psiInv]
    rw [dist_eq_norm, hinv0, sub_zero, psiInv_norm]
    have h1 : 2 * r0 * mu (q - c0) ≤ 2 * r0 * (2 * ‖q - c0‖) :=
      mul_le_mul_of_nonneg_left (mu_le_two_norm (q - c0)) (by positivity [r0_pos])
    have h2 : 4 * r0 * ‖q - c0‖ < 4 * r0 * (ε / (4 * r0)) := mul_lt_mul_of_pos_left hq (by positivity [r0_pos])
    have h3 : 4 * r0 * (ε / (4 * r0)) = ε := by field_simp [r0_pos.ne']
    linarith
  · have hEq : psiInv =ᶠ[nhds p] fun q => (((2 * r0 * mu (q - c0) / ‖q - c0‖ : ℝ) : ℂ) * (q - c0)) := by
      filter_upwards [(isOpen_ne.preimage (continuous_id.sub continuous_const)).mem_nhds hw] with q hq
      have hq' : q - c0 ≠ 0 := hq
      simp [psiInv, hq']
    have hsub : ContinuousAt (fun q : ℂ => q - c0) p := continuousAt_id.sub continuousAt_const
    exact ContinuousAt.congr ((Complex.continuous_ofReal.continuousAt.comp
      ((continuousAt_const.mul (continuous_mu.continuousAt.comp hsub)).div
        (continuous_norm.continuousAt.comp hsub) (norm_ne_zero_iff.mpr hw))).mul hsub) hEq.symm

def psi : ℂ ≃ₜ ℂ :=
  ⟨⟨psiFun, psiInv, psi_left_inv, psi_right_inv⟩, continuous_psiFun, continuous_psiInv⟩

#print axioms psi
end Poincare4D.H3Y.Model
