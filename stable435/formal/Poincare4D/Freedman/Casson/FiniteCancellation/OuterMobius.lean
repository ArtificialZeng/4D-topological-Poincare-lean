import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-! A nondegenerate transverse strip through the entire radial annulus.
The endpoint phase agrees exactly with the parent normal rotation. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CassonNormalProduct
open Set Metric Topology

def outerMobius (t a : ℝ) : ℂ := ((t:ℂ)+Complex.I*a)/(1-Complex.I*a*t)

private theorem mobius_den_ne (t a : ℝ) : (1-Complex.I*(a:ℂ)*t)≠0 := by
  intro h
  have hh := congrArg Complex.re h
  simp at hh

theorem continuous_outerMobius : Continuous (fun p : ℝ×ℝ=>outerMobius p.1 p.2) := by
  unfold outerMobius
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro p
    exact mobius_den_ne p.1 p.2

theorem outerMobius_zero (t : ℝ) : outerMobius t 0=(t:ℂ) := by simp [outerMobius]

theorem outerMobius_re (t a : ℝ) : (outerMobius t a).re=t*(1-a^2)/(1+a^2*t^2) := by
  simp only [outerMobius,Complex.div_re,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Complex.one_re,Complex.one_im,Complex.normSq_apply]
  ring

theorem outerMobius_im (t a : ℝ) : (outerMobius t a).im=a*(1+t^2)/(1+a^2*t^2) := by
  simp only [outerMobius,Complex.div_im,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Complex.one_re,Complex.one_im,Complex.normSq_apply]
  ring

/-- Both parameters are recovered; the radial center t=0 does not collapse. -/
theorem outerMobius_injective {t u a b : ℝ} (ha : |a|<1) (hb : |b|<1)
    (h : outerMobius t a=outerMobius u b) : t=u ∧ a=b := by
  have he := (div_eq_div_iff (mobius_den_ne t a) (mobius_den_ne u b)).mp h
  have hr := congrArg Complex.re he
  have hi := congrArg Complex.im he
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im] at hr hi
  have hab : a*b<1 := (le_abs_self (a*b)).trans_lt (by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hb.le (abs_nonneg a)).trans_lt (by simpa using ha))
  have htu : t=u := by
    have hm : (t-u)*(1-a*b)=0 := by nlinarith [hr]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (by linarith))
  subst u
  have hab' : a=b := by
    have hm : (a-b)*(1+t*t)=0 := by nlinarith [hi]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (by nlinarith [sq_nonneg t]))
  exact ⟨rfl,hab'⟩

theorem normSq_outerMobius (t a : ℝ) :
    Complex.normSq (outerMobius t a)=(t^2+a^2)/(1+a^2*t^2) := by
  rw [outerMobius,Complex.normSq_div]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Complex.one_re,Complex.one_im]
  congr 1 <;> ring

theorem norm_outerMobius_le_one {t a : ℝ} (ht : |t|≤1) (ha : |a|≤1) :
    ‖outerMobius t a‖≤1 := by
  have ht2 : t^2≤1 := by nlinarith [abs_le.mp ht]
  have ha2 : a^2≤1 := by nlinarith [abs_le.mp ha]
  have hd : 0<1+a^2*t^2 := by positivity
  have hq : Complex.normSq (outerMobius t a)≤1 := by
    rw [normSq_outerMobius,div_le_one hd]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht2) (sub_nonneg.mpr ha2)]
  rw [Complex.normSq_eq_norm_sq] at hq
  nlinarith [norm_nonneg (outerMobius t a)]

theorem outerMobius_one (a : ℝ) :
    outerMobius 1 a=(Circle.exp (2*Real.arctan a):ℂ) := by
  have hd : 0<1+a^2 := by positivity
  have hs : (Real.sqrt (1+a^2))^2=1+a^2 := Real.sq_sqrt hd.le
  have hs0 : Real.sqrt (1+a^2)≠0 := (Real.sqrt_pos.mpr hd).ne'
  apply Complex.ext
  · rw [outerMobius_re,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Real.cos_two_mul,
      Real.cos_sq_arctan]
    norm_num only [one_pow,one_mul,mul_one]
    field_simp
    ring
  · rw [outerMobius_im,Circle.coe_exp,Complex.exp_ofReal_mul_I_im,Real.sin_two_mul,
      Real.sin_arctan,Real.cos_arctan]
    norm_num only [one_pow,mul_one]
    field_simp
    rw [hs]

end Poincare4D.CassonNormalProduct
