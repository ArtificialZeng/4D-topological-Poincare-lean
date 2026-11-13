import HNFAlgebra
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped ContDiff
namespace Poincare4D.H1.Handle

def HNFdensity (e r : ℝ) : ℝ :=
  Real.exp (-((r-1)/e) * Real.smoothTransition ((r-1)/e))
def HNFradius (e r : ℝ) : ℝ := ∫ t in (0 : ℝ)..r, HNFdensity e t

theorem HNFdensity_pos (e r : ℝ) : 0 < HNFdensity e r := Real.exp_pos _

theorem HNFdensity_smooth (e : ℝ) : ContDiff ℝ ∞ (HNFdensity e) := by
  unfold HNFdensity
  exact ContDiff.exp ((contDiff_id.sub contDiff_const).div_const e |>.neg |>.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const e)))

theorem HNFdensity_eq_one {e r : ℝ} (he : 0 < e) (hr : r ≤ 1) : HNFdensity e r = 1 := by
  unfold HNFdensity
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) he.le)]
  simp

theorem HNFdensity_tail {e r : ℝ} (he : 0 < e) (hr : 1+e ≤ r) :
    HNFdensity e r = Real.exp (-((r-1)/e)) := by
  unfold HNFdensity
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ he).2 (by linarith))]
  simp

theorem HNFradius_deriv (e r : ℝ) : deriv (HNFradius e) r = HNFdensity e r :=
  Continuous.deriv_integral _ (HNFdensity_smooth e).continuous 0 r

theorem HNFradius_strictMono (e : ℝ) : StrictMono (HNFradius e) := by
  apply strictMono_of_deriv_pos
  intro r
  rw [HNFradius_deriv]
  exact HNFdensity_pos e r

theorem HNFradius_eq_self {e r : ℝ} (he : 0 < e) (hr : r ≤ 1) : HNFradius e r = r := by
  unfold HNFradius
  calc
    (∫ t in (0 : ℝ)..r, HNFdensity e t) = ∫ _t in (0 : ℝ)..r, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      apply HNFdensity_eq_one he
      rcases Set.mem_uIcc.1 ht with h | h <;> linarith [h.1, h.2]
    _ = r := by simp

theorem HNFradius_sign {e : ℝ} (he : 0 < e) (r : ℝ) :
    (1 ≤ HNFradius e r ↔ 1 ≤ r) := by
  calc
    (1 ≤ HNFradius e r) ↔ (HNFradius e 1 ≤ HNFradius e r) := by
      rw [HNFradius_eq_self he (le_refl (1 : ℝ))]
    _ ↔ 1 ≤ r := (HNFradius_strictMono e).le_iff_le

theorem HNFradius_smooth (e : ℝ) : ContDiff ℝ ∞ (HNFradius e) := by
  apply contDiff_infty_iff_deriv.2
  constructor
  · intro r
    exact ((HNFdensity_smooth e).continuous.integral_hasStrictDerivAt 0 r).hasDerivAt.differentiableAt
  · have heq : deriv (HNFradius e) = HNFdensity e := funext (HNFradius_deriv e)
    rw [heq]
    exact HNFdensity_smooth e
end Poincare4D.H1.Handle
