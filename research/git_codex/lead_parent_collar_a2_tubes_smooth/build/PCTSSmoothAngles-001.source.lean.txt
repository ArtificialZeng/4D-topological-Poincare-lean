import PCTSSmoothOutside

noncomputable section
set_option autoImplicit false
open Set Metric
namespace Poincare4D.ParentCollarLead
namespace PCTS
open ThreeStageSmoothAtlas PCA2
open BoundaryPeriodicLocal (gap epsilon phaseConstant leftParameter rightParameter)
open GlobalSelfPlumbing (normalRadius portRadius Ambient)

/-- The regularized weight remains a convex weight at every scale. -/
theorem smoothWeight_bounds (d σ : ℝ) : 0 ≤ smoothWeight d σ ∧ smoothWeight d σ ≤ 1 := by
  have h₁ := sq_lip_a (σ-gap/2) (σ+gap/2) d
  have h₂ := sq_lip_a (σ+gap/2) (σ-gap/2) d
  have he₁ : σ-gap/2-(σ+gap/2) = -gap := by ring
  have he₂ : σ+gap/2-(σ-gap/2) = gap := by ring
  rw [he₁] at h₁
  rw [he₂] at h₂
  norm_num [gap,normalRadius,portRadius] at h₁ h₂
  unfold smoothWeight
  norm_num [gap,normalRadius,portRadius]
  constructor <;> linarith

/-- The negative local base angle differs from the appropriate endpoint angle by at most d/2. -/
theorem local_beta_bound (negative j : Bool) (d τ u : ℝ)
    (hd : 0 ≤ d) (hd' : d ≤ 1/128) (hu : |u| ≤ 1/16)
    (ht : 0 ≤ jSide j * (τ-jTau j)) (ht' : jSide j * (τ-jTau j) ≤ 1/128) :
    let b := collarBase negative d
      (AffineMap.lineMap (leftParameter negative) (rightParameter negative) (2*τ),u)
    |b.2 - (if negative && j then 3*Real.pi/2 else Real.pi/2) - u/2| ≤ d/2 := by
  cases negative with
  | false =>
    simp [collarBase]
    positivity
  | true =>
    let s := AffineMap.lineMap (leftParameter true) (rightParameter true) (2*τ)
    have hs : s = Real.pi/2-gap + (2*Real.pi+1/2)*τ := by
      dsimp [s]
      norm_num [leftParameter,rightParameter,lineMap_real,gap,normalRadius,portRadius]
      ring
    have hg := graph_lip_le (d := d) (d' := 0) (by norm_num) hd (s+u/2)
    rw [sub_zero,smoothGraph_zero] at hg
    have hπ := Real.pi_pos
    have hπ4 := Real.pi_le_four
    obtain ⟨hul,huu⟩ := abs_le.mp hu
    cases j with
    | false =>
      simp only [jSide,jTau,Bool.false_eq_true,↓reduceIte,one_mul,sub_zero] at ht ht'
      have hprod : (2*Real.pi+1/2)*τ ≤ 17/256 := by
        nlinarith [mul_nonneg ht (by linarith : 0 ≤ 4-Real.pi)]
      have hcut : s+u/2 ≤ Real.pi/2 := by
        rw [hs]; norm_num [gap,normalRadius,portRadius] at *; linarith
      have hcut' : s+u/2 ≤ 3*Real.pi/2 := by linarith
      simp only [BoundaryLocalFlowbox.graph, max_eq_right (by linarith : s+u/2-Real.pi/2 ≤ 0),
        max_eq_right (by linarith : s+u/2-3*Real.pi/2 ≤ 0),mul_zero,add_zero,sub_zero] at hg
      change |(smoothGraph d (s+u/2)+s+3*u/2)/2 - Real.pi/2-u/2| ≤ d/2
      rw [abs_le] at hg ⊢
      constructor <;> linarith
    | true =>
      simp only [jSide,jTau,↓reduceIte,neg_one_mul] at ht ht'
      have hprod : (2*Real.pi+1/2)*(1/2-τ) ≤ 17/256 := by
        nlinarith [mul_nonneg (show 0 ≤ 1/2-τ by linarith) (by linarith : 0 ≤ 4-Real.pi)]
      have hcut : 3*Real.pi/2 ≤ s+u/2 := by
        rw [hs]; norm_num [gap,normalRadius,portRadius] at *; linarith
      have hcut' : Real.pi/2 ≤ s+u/2 := by linarith
      simp only [BoundaryLocalFlowbox.graph,max_eq_left (by linarith : 0 ≤ s+u/2-Real.pi/2),
        max_eq_left (by linarith : 0 ≤ s+u/2-3*Real.pi/2)] at hg
      change |(smoothGraph d (s+u/2)+s+3*u/2)/2 - 3*Real.pi/2-u/2| ≤ d/2
      rw [abs_le] at hg ⊢
      constructor <;> linarith

/-- Uniform local alpha window, including both signs and both used cones. -/
theorem local_alpha_bound (negative j : Bool) (lam : ℝ → ℝ) (q : Ambient)
    (hd : regDepth lam (-q.1.im) q.2 ≤ 1/128)
    (hu : |q.2.re| ≤ 1/16) (hv : |q.2.im| ≤ 1/16)
    (ht : 0 ≤ jSide j * (q.1.re-jTau j))
    (ht' : jSide j * (q.1.re-jTau j) ≤ 1/128) :
    |(jLocalR negative j lam q).2.re - Real.pi/2| < 1/4 := by
  let d := regDepth lam (-q.1.im) q.2
  let b := collarBase negative d
    (AffineMap.lineMap (leftParameter negative) (rightParameter negative) (2*q.1.re),q.2.re)
  have hb := local_beta_bound negative j d q.1.re q.2.re (Real.sqrt_nonneg _) hd hu ht ht'
  change |b.2 - (if negative && j then 3*Real.pi/2 else Real.pi/2) - q.2.re/2| ≤ d/2 at hb
  have hw := smoothWeight_bounds d b.1
  have hwu : |smoothWeight d b.1 * q.2.im| ≤ 1/16 := by
    rw [abs_mul,abs_of_nonneg hw.1]
    exact (mul_le_mul_of_nonneg_left hv hw.1).trans (by linarith [hw.2])
  have hwv : |(1-smoothWeight d b.1) * q.2.im| ≤ 1/16 := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hw.2)]
    exact (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hw.2)).trans (by linarith [hw.1])
  rw [abs_le] at hb hu hwu hwv
  cases negative <;> cases j <;>
    simp only [Bool.false_eq_true,↓reduceIte,Bool.and_self,Bool.and_false,Bool.false_and,
      Bool.true_and] at hb <;>
    change |(_ : ℝ)-Real.pi/2| < 1/4
  all_goals simp only [jLocalR,epsilon,phaseConstant,↓reduceIte,Bool.false_eq_true]
  all_goals change |(_ : ℝ)-Real.pi/2| < 1/4
  all_goals rw [abs_lt]; constructor <;> dsimp [b,d] at * <;> linarith

end PCTS
end Poincare4D.ParentCollarLead
