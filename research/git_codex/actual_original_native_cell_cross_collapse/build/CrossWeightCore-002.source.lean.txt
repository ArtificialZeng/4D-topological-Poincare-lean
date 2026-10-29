import NativeCrossCollapseTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualNativeCellCollapse
open Set Function Metric Topology unitInterval

lemma cross_weight_nonneg (a b : ℝ) : 0≤crossWeight a b :=
  le_min zero_le_one (le_max_left _ _)

lemma cross_weight_le_one (a b : ℝ) : crossWeight a b≤1 := min_le_left _ _

lemma cross_weight_zero_of_le {a b : ℝ} (ha : 0≤a) (hab : a≤b) : crossWeight a b=0 := by
  have hd : 0≤max a b := ha.trans (le_max_left _ _)
  have hq : 2*(a-b)/(max a b)≤0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd
  rw [crossWeight,max_eq_left hq,min_eq_right zero_le_one]

lemma cross_weight_one_of_double {a b : ℝ} (ha : 0<a) (_hb : 0≤b) (hab : 2*b≤a) :
    crossWeight a b=1 := by
  have hba : b≤a := by linarith
  have hq : 1≤2*(a-b)/a := (le_div_iff₀ ha).mpr (by linarith)
  rw [crossWeight,max_eq_left hba,max_eq_right (zero_le_one.trans hq),min_eq_left hq]

lemma cross_norm_decreases (p : ℂ × ℂ) :
    ‖(crossRetraction p).1‖≤‖p.1‖ ∧ ‖(crossRetraction p).2‖≤‖p.2‖ := by
  constructor
  · change ‖crossWeight ‖p.1‖ ‖p.2‖ • p.1‖≤‖p.1‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (cross_weight_nonneg _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (cross_weight_le_one _ _)
  · change ‖crossWeight ‖p.2‖ ‖p.1‖ • p.2‖≤‖p.2‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (cross_weight_nonneg _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (cross_weight_le_one _ _)

lemma cross_maps_axes (p : ℂ × ℂ) : crossRetraction p∈coreAxes := by
  by_cases h : ‖p.2‖≤‖p.1‖
  · apply Or.inl
    change crossWeight ‖p.2‖ ‖p.1‖ • p.2=0
    rw [cross_weight_zero_of_le (norm_nonneg _) h,zero_smul]
  · apply Or.inr
    change crossWeight ‖p.1‖ ‖p.2‖ • p.1=0
    rw [cross_weight_zero_of_le (norm_nonneg _) (le_of_not_ge h),zero_smul]

lemma cross_zero : crossRetraction (0 : ℂ × ℂ)=0 := by
  apply Prod.ext <;> simp [crossRetraction]

lemma cross_left_retraction {p : ℂ × ℂ} (hp : 2*‖p.2‖≤‖p.1‖) : crossRetraction p=(p.1,0) := by
  by_cases hx : p.1=0
  · have hy : p.2=0 := by
      apply norm_eq_zero.mp
      have hn := norm_nonneg p.2
      rw [hx,norm_zero] at hp
      linarith
    simp [crossRetraction,hx,hy]
  · have hpos := norm_pos_iff.mpr hx
    have hle : ‖p.2‖≤‖p.1‖ := by linarith [norm_nonneg p.2]
    simp only [crossRetraction,cross_weight_one_of_double hpos (norm_nonneg _) hp,
      cross_weight_zero_of_le (norm_nonneg _) hle,one_smul,zero_smul]

lemma cross_swap (p : ℂ × ℂ) : crossRetraction p.swap=(crossRetraction p).swap := rfl

lemma cross_right_retraction {p : ℂ × ℂ} (hp : 2*‖p.1‖≤‖p.2‖) : crossRetraction p=(0,p.2) := by
  have h := congrArg Prod.swap (cross_left_retraction (p := p.swap) hp)
  rw [cross_swap,Prod.swap_swap] at h
  exact h

lemma cross_fixed {p : ℂ × ℂ} (hp : p∈coreAxes) : crossRetraction p=p := by
  rcases p with ⟨x,y⟩
  change y=0 ∨ x=0 at hp
  obtain hy|hx := hp
  · subst y
    exact cross_left_retraction (by simpa only [norm_zero,mul_zero] using norm_nonneg x)
  · subst x
    exact cross_right_retraction (by simpa only [norm_zero,mul_zero] using norm_nonneg y)


end Poincare4D.ActualNativeCellCollapse
#print axioms Poincare4D.ActualNativeCellCollapse.cross_maps_axes
#print Poincare4D.ActualDoublePointPlumbing.closedPolydisk
