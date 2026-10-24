import VariablePhysicalTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualC3VariableWidthPhysical
open Set Topology Function unitInterval
open scoped ContDiff
open ActualC3VariableWidth (smoothMax width H variableWidthRoundingTarget)
open ActualC3SupportedRounding (eps chi K)
open ActualC3NegativeNativeReadout (negativePhysical)
open ActualIncomingJointCollar (phase phase_smooth)

lemma width_bounds (s : I) (t : ℝ) : 0 ≤ width s t ∧ width s t ≤ eps := by
  have he := ActualC3SupportedRounding.eps_pos
  obtain ⟨h0,h1⟩ := ActualC3SupportedRounding.weight_bounds s t
  unfold width
  constructor <;> nlinarith

lemma chi_pos {t : ℝ} (h0 : 5/64 < t) (h1 : t < 11/64) : 0 < chi t := by
  unfold chi
  exact mul_pos (Real.smoothTransition.pos_of_pos (by linarith))
    (Real.smoothTransition.pos_of_pos (by linarith))

lemma width_one_pos {t : ℝ} (h0 : 5/64 < t) (h1 : t < 11/64) :
    0 < width 1 t := by
  change 0 < 1 * eps * chi t
  rw [one_mul]
  exact mul_pos ActualC3SupportedRounding.eps_pos (chi_pos h0 h1)

lemma width_contDiff (s : I) : ContDiff ℝ ∞ (width s) :=
  contDiff_const.mul ActualC3SupportedRounding.chi_contDiff

lemma continuous_H : Continuous H := by
  have hc := ActualC3SupportedRounding.chi_contDiff.continuous
  have hb := ActualC3VariableWidth.smoothMax_continuous
  unfold H ActualC3SmoothCrease.creaseMap width
  fun_prop

lemma H_zero (x : ℝ × ℝ) : H (0,x) = negativePhysical x := by
  apply Eq.trans _ (ActualC3SmoothCrease.creaseMap_max x)
  apply ActualC3SmoothCrease.creaseMap_congr
  change smoothMax (0 * eps * chi x.1, x.2-1/8) = _
  rw [zero_mul,zero_mul]
  exact ActualC3VariableWidth.smoothMax_zero _

lemma H_outside (s : I) (x : ℝ × ℝ) (hx : x ∉ K) : H (s,x) = negativePhysical x := by
  apply Eq.trans _ (ActualC3SmoothCrease.creaseMap_max x)
  apply ActualC3SmoothCrease.creaseMap_congr
  apply ActualC3VariableWidth.smoothMax_eq_max
  rw [max_eq_left (width_bounds s x.1).1]
  by_cases h0 : 5/64 ≤ x.1
  · by_cases h1 : x.1 ≤ 11/64
    · have hq : eps < |x.2-1/8| := lt_of_not_ge (fun hq => hx ⟨h0,h1,hq⟩)
      exact (width_bounds s x.1).2.trans hq.le
    · have hchi := ActualC3SupportedRounding.chi_zero_right (le_of_lt (lt_of_not_ge h1))
      simp only [width,hchi,mul_zero]
      exact abs_nonneg _
  · have hchi := ActualC3SupportedRounding.chi_zero_left (le_of_lt (lt_of_not_ge h0))
    simp only [width,hchi,mul_zero]
    exact abs_nonneg _

/-- The original physical H expressed in the already proved arbitrary-B rank coordinates. -/
def profile (s : I) (y : ℝ × ℝ) : ℝ := smoothMax (width s (1-8*y.1),y.2)

lemma H_eq_rank (s : I) :
    (fun x => H (s,x)) = ActualC3SmoothCreaseRank.creaseMap (profile s) ∘
      ActualC3SmoothCreaseRank.actualAffine := by
  funext x
  have ht : 1-8*((1-x.1)/8) = x.1 := by ring
  have hk : 2-8*((1-x.1)/8) = 1+x.1 := by ring
  simp only [H, ActualC3SmoothCrease.creaseMap, ActualC3SmoothCreaseRank.creaseMap,
    ActualC3SmoothCreaseRank.actualAffine, profile, comp_apply, ht, hk, add_sub_assoc]

lemma profile_contDiffAt {x : ℝ × ℝ} (h0 : 5/64 < x.1) (h1 : x.1 < 11/64) :
    ContDiffAt ℝ ∞ (profile 1) (ActualC3SmoothCreaseRank.actualAffine x) := by
  have htime : 1-8*(ActualC3SmoothCreaseRank.actualAffine x).1 = x.1 := by
    dsimp [ActualC3SmoothCreaseRank.actualAffine]
    ring
  have hp : 0 < width 1 (1-8*(ActualC3SmoothCreaseRank.actualAffine x).1) := by
    rw [htime]
    exact width_one_pos h0 h1
  exact (ActualC3VariableWidth.smoothMax_contDiffAt hp).comp _
    (((width_contDiff 1).contDiffAt.comp _
      (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_fst))).prodMk contDiffAt_snd)

lemma rank_map_contDiffAt {B : ℝ × ℝ → ℝ} {y : ℝ × ℝ}
    (hB : ContDiffAt ℝ ∞ B y) : ContDiffAt ℝ ∞ (ActualC3SmoothCreaseRank.creaseMap B) y := by
  have hp : ContDiffAt ℝ ∞
      (fun x : ℝ × ℝ => phase (3*Real.pi/2+x.2-B x)) y :=
    phase_smooth.contDiffAt.comp y ((contDiffAt_const.add contDiffAt_snd).sub hB)
  exact (contDiffAt_fst.smul hp).prodMk
    ((contDiffAt_fst.add ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_fst)).mul hB)).smul hp)

lemma H_one_regular (x : ℝ × ℝ) (h0 : 5/64 < x.1) (h1 : x.1 < 11/64) :
    ContDiffAt ℝ ∞ (fun y => H (1,y)) x ∧
    DifferentiableAt ℝ (fun y => H (1,y)) x ∧
    Injective (fderiv ℝ (fun y => H (1,y)) x) := by
  have hB := profile_contDiffAt h0 h1
  have hD := ActualC3SmoothCreaseRank.actualCrease_differentiable_injective
    (by linarith : (1/16 : ℝ) < x.1) (by linarith : x.1 < 3/16)
    (hB.differentiableAt (by simp))
  rw [H_eq_rank]
  exact ⟨(rank_map_contDiffAt hB).comp x ActualC3SmoothCreaseRank.actualAffine_contDiff.contDiffAt,
    hD⟩

end Poincare4D.ActualC3VariableWidthPhysical
