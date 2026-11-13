import HMRetract
import RevHHR2Checks

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff
namespace Poincare4D.H1.Handle.HM

theorem beta_contDiff : ContDiff ℝ ∞ beta := by
  unfold beta
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const 999)

theorem beta_hasDeriv (s : ℝ) : HasDerivAt beta (deriv beta s) s :=
  ((beta_contDiff.differentiable (by norm_num)) s).hasDerivAt

/-- The handle function in the two squared radii, extended to all real arguments. -/
def radialMu (a b : ℝ) : ℝ := a-b-1+2*beta (a+2*b)

theorem radialMu_hasDeriv (a b : ℝ) :
    HasDerivAt (fun a => radialMu a b) (1+2*deriv beta (a+2*b)) a := by
  have h := (((hasDerivAt_id a).sub_const b).sub_const 1).add
    (((beta_hasDeriv (a+2*b)).comp a ((hasDerivAt_id a).add_const (2*b))).const_mul 2)
  convert h using 1 <;> (try funext y) <;> simp [radialMu, Pi.add_apply, Function.comp_apply] <;> ring

theorem radialMu_deriv_lower (a b : ℝ) :
    (1:ℝ)/2 ≤ deriv (fun a => radialMu a b) a := by
  rw [(radialMu_hasDeriv a b).deriv]
  have h := (abs_lt.mp (RevHHSlope.beta_slope (a+2*b))).1
  linarith

theorem radialMu_strictMono (b : ℝ) : StrictMono (fun a => radialMu a b) := by
  apply strictMono_of_deriv_pos
  intro a
  have h := radialMu_deriv_lower a b
  linarith

theorem radialMu_continuous : Continuous (fun q : ℝ × ℝ => radialMu q.1 q.2) := by
  unfold radialMu
  exact ((continuous_fst.sub continuous_snd).sub continuous_const).add
    (continuous_const.mul (beta_contDiff.continuous.comp (continuous_fst.add (continuous_const.mul continuous_snd))))

theorem radialMu_abs_bound (b a c : ℝ) :
    |c-a| ≤ 2*|radialMu c b-radialMu a b| := by
  have hd : Differentiable ℝ (fun a => radialMu a b) := fun a =>
    (radialMu_hasDeriv a b).differentiableAt
  rcases le_total a c with h | h
  · have hb := mul_sub_le_image_sub_of_le_deriv hd (fun a => radialMu_deriv_lower a b) h
    have hm := (radialMu_strictMono b).monotone h
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr hm)]
    linarith
  · have hb := mul_sub_le_image_sub_of_le_deriv hd (fun a => radialMu_deriv_lower a b) h
    have hm := (radialMu_strictMono b).monotone h
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (sub_nonpos.mpr hm)]
    linarith

theorem radialRoot_exists (b : ℝ) : ∃ a : ℝ, radialMu a b = 0 := by
  have hc : Continuous (fun a => radialMu a b) :=
    radialMu_continuous.comp (continuous_id.prodMk continuous_const)
  have hl : radialMu (b-1) b ≤ 0 := by
    unfold radialMu
    have := beta_le_one (b-1+2*b)
    linarith
  have hu : 0 ≤ radialMu (b+1) b := by
    unfold radialMu
    have := beta_nonneg (b+1+2*b)
    linarith
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc (show b-1 ≤ b+1 by linarith)
    hc.continuousOn (show 0 ∈ Icc (radialMu (b-1) b) (radialMu (b+1) b) from ⟨hl,hu⟩)
  exact ⟨a,he⟩

def radialRoot (b : ℝ) : ℝ := Classical.choose (radialRoot_exists b)

theorem radialRoot_eq (b : ℝ) : radialMu (radialRoot b) b = 0 :=
  Classical.choose_spec (radialRoot_exists b)

theorem radialRoot_le_iff (a b : ℝ) : radialRoot b ≤ a ↔ 0 ≤ radialMu a b := by
  rw [← radialRoot_eq b]
  exact (radialMu_strictMono b).le_iff_le.symm

theorem radialRoot_eq_iff (a b : ℝ) : radialRoot b = a ↔ radialMu a b = 0 := by
  constructor
  · intro h
    rw [← h, radialRoot_eq]
  · intro h
    apply (radialMu_strictMono b).injective
    change radialMu (radialRoot b) b = radialMu a b
    rw [h, radialRoot_eq]

theorem radialRoot_continuous : Continuous radialRoot := by
  apply continuous_iff_continuousAt.mpr
  intro b
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have hc : Continuous (fun c => radialMu (radialRoot b) c) :=
    radialMu_continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨δ,hδ,hcδ⟩ := Metric.continuousAt_iff.mp hc.continuousAt (ε/2) (by linarith)
  refine ⟨δ,hδ,?_⟩
  intro c hc
  have hm := hcδ hc
  rw [radialRoot_eq, Real.dist_eq, sub_zero] at hm
  have hr := radialMu_abs_bound c (radialRoot c) (radialRoot b)
  rw [radialRoot_eq, sub_zero] at hr
  rw [Real.dist_eq, abs_sub_comm]
  linarith

end Poincare4D.H1.Handle.HM
