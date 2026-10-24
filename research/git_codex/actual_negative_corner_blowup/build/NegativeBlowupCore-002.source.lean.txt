import NegativeBlowupTarget
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNegativeCornerBlowup
open Set Function
open scoped ContDiff
open ThreeStageSmoothAtlas

lemma polar_sq (R A : ℝ) : (R*Real.cos A)^2+(R*Real.sin A)^2=R^2 := by
  linear_combination R^2 * Real.sin_sq_add_cos_sq A

lemma inverse_u (d σ θ : ℝ) :
    θ+σ-smoothGraph d (θ-σ) =
      2*θ-2*Real.pi-Real.sqrt ((θ-σ-Real.pi/2)^2+d^2)+
        Real.sqrt ((θ-σ-3*Real.pi/2)^2+d^2) := by
  unfold smoothGraph smoothMax
  ring

lemma blowup_inverse_u (inner right : Bool) (R A : ℝ) (hR : 0≤R) :
    (phaseSigma inner right R A).2+(phaseSigma inner right R A).1-
      smoothGraph (R*Real.sin A)
        ((phaseSigma inner right R A).2-(phaseSigma inner right R A).1) =
      blowupU inner right R A := by
  rw [inverse_u]
  have hp := polar_sq R A
  have hsq : Real.sqrt (R^2)=R := Real.sqrt_sq hR
  cases inner <;> cases right <;> simp only [phaseSigma, blowupU, Bool.false_eq_true, ite_false, ite_true]
  · have h1 : (Real.pi/2-R*Real.cos A-Real.pi/2)^2+(R*Real.sin A)^2=R^2 := by nlinarith [hp]
    have h2 : (Real.pi/2-R*Real.cos A-3*Real.pi/2)^2+(R*Real.sin A)^2=
        Real.pi^2+2*Real.pi*R*Real.cos A+R^2 := by nlinarith [hp]
    rw [h1,h2,hsq]
    ring
  · have h1 : (3*Real.pi/2- -R*Real.cos A-Real.pi/2)^2+(R*Real.sin A)^2=
        Real.pi^2+2*Real.pi*R*Real.cos A+R^2 := by nlinarith [hp]
    have h2 : (3*Real.pi/2- -R*Real.cos A-3*Real.pi/2)^2+(R*Real.sin A)^2=R^2 := by nlinarith [hp]
    rw [h1,h2,hsq]
    ring
  · have h1 : (Real.pi/2+R*Real.cos A-0-Real.pi/2)^2+(R*Real.sin A)^2=R^2 := by nlinarith [hp]
    have h2 : (Real.pi/2+R*Real.cos A-0-3*Real.pi/2)^2+(R*Real.sin A)^2=
        Real.pi^2-2*Real.pi*R*Real.cos A+R^2 := by nlinarith [hp]
    rw [h1,h2,hsq]
    ring
  · have h1 : (3*Real.pi/2-R*Real.cos A-0-Real.pi/2)^2+(R*Real.sin A)^2=
        Real.pi^2-2*Real.pi*R*Real.cos A+R^2 := by nlinarith [hp]
    have h2 : (3*Real.pi/2-R*Real.cos A-0-3*Real.pi/2)^2+(R*Real.sin A)^2=R^2 := by nlinarith [hp]
    rw [h1,h2,hsq]
    ring

lemma blowup_inverse (inner right : Bool) (R A : ℝ) (hR : 0≤R) :
    collarBaseInv true (R*Real.sin A) (phaseSigma inner right R A)=
      blowupBase inner right (R,A) := by
  simp only [collarBaseInv,ite_true,blowupBase]
  rw [blowup_inverse_u inner right R A hR]

lemma blowup_forward (inner right : Bool) (R A : ℝ) (hR : 0≤R) :
    collarBase true (R*Real.sin A) (blowupBase inner right (R,A))=
      phaseSigma inner right R A := by
  rw [← blowup_inverse inner right R A hR]
  exact collarBase_baseInv true _ _

lemma blowup_zero (inner right : Bool) (A : ℝ) :
    blowupBase inner right (0,A)=(if right then 3*Real.pi/2 else Real.pi/2,0) := by
  have hp : Real.sqrt (Real.pi^2)=Real.pi := Real.sqrt_sq Real.pi_pos.le
  cases inner <;> cases right <;>
    simp [blowupBase,phaseSigma,blowupU,hp]

lemma radicand_pos (inner : Bool) (R A : ℝ) (hR : |R|<Real.pi/2) :
    0<(if inner then Real.pi^2-2*Real.pi*R*Real.cos A+R^2
       else Real.pi^2+2*Real.pi*R*Real.cos A+R^2) := by
  have hab : |R*Real.cos A|≤|R| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg R) (Real.abs_cos_le_one A)
  have hh := lt_of_le_of_lt hab hR
  have hp := polar_sq R A
  cases inner
  · simp only [Bool.false_eq_true,ite_false]
    have hpos : 0<Real.pi+R*Real.cos A := by
      have := neg_le_abs (R*Real.cos A)
      linarith [Real.pi_pos]
    nlinarith [sq_pos_of_pos hpos,sq_nonneg (R*Real.sin A)]
  · simp only [ite_true]
    have hpos : 0<Real.pi-R*Real.cos A := by
      have := le_abs_self (R*Real.cos A)
      linarith [Real.pi_pos]
    nlinarith [sq_pos_of_pos hpos,sq_nonneg (R*Real.sin A)]

lemma blowupU_smooth (inner right : Bool) (x : ℝ × ℝ) (hx : |x.1|<Real.pi/2) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => blowupU inner right y.1 y.2) x := by
  have hm : ContDiffAt ℝ ∞
      (fun y : ℝ × ℝ => Real.sqrt (Real.pi^2-2*Real.pi*y.1*Real.cos y.2+y.1^2)) x :=
    (by fun_prop : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ =>
      Real.pi^2-2*Real.pi*y.1*Real.cos y.2+y.1^2) x).sqrt
        (ne_of_gt (radicand_pos true x.1 x.2 hx))
  have hp : ContDiffAt ℝ ∞
      (fun y : ℝ × ℝ => Real.sqrt (Real.pi^2+2*Real.pi*y.1*Real.cos y.2+y.1^2)) x :=
    (by fun_prop : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ =>
      Real.pi^2+2*Real.pi*y.1*Real.cos y.2+y.1^2) x).sqrt
        (ne_of_gt (radicand_pos false x.1 x.2 hx))
  cases inner <;> cases right <;>
    simp only [blowupU,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

lemma blowup_smooth (inner right : Bool) (x : ℝ × ℝ) (hx : |x.1|<Real.pi/2) :
    ContDiffAt ℝ ∞ (blowupBase inner right) x := by
  have hu := blowupU_smooth inner right x hx
  have hs : ContDiff ℝ ∞ (fun y : ℝ × ℝ => phaseSigma inner right y.1 y.2) := by
    cases inner <;> cases right <;>
      simp only [phaseSigma,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  unfold blowupBase
  exact ((hs.contDiffAt.snd.sub hs.contDiffAt.fst).sub (hu.div_const 2)).prodMk hu

end Poincare4D.ActualNegativeCornerBlowup
