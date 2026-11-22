import A9XStatementsR32
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.A9X

def seamPolynomial (x : ℝ) : ℝ := 6*x^2-4*x^3

private theorem seamPolynomial_derivative (x : ℝ) :
    HasDerivAt seamPolynomial (12*x-12*x^2) x := by
  unfold seamPolynomial
  have h := (((hasDerivAt_id x).pow 2).const_mul (6 : ℝ)).sub
    (((hasDerivAt_id x).pow 3).const_mul (4 : ℝ))
  convert h using 1
  · rfl
  · norm_num [id]
    ring

private theorem seamPolynomial_second_at_zero :
    HasDerivAt (fun x : ℝ => 12*x-12*x^2) 12 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul (12 : ℝ)).sub
    (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (12 : ℝ))
  convert h using 1
  · rfl
  · norm_num [id]

/-- The positive seam has equal first derivatives and unequal second
derivatives. This result works with equality on any two half-intervals. -/
theorem seamPolynomial_no_C2 {g : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hleft : EqOn g (fun _ => 0) (Ioc (-ε) 0))
    (hright : EqOn g seamPolynomial (Ico 0 ε)) :
    ¬ ContDiffAt ℝ 2 g 0 := by
  intro hg
  have hl₀ : (0 : ℝ) ∈ Ioc (-ε) 0 := ⟨by linarith,le_rfl⟩
  have hr₀ : (0 : ℝ) ∈ Ico 0 ε := ⟨le_rfl,hε⟩
  have hd : HasDerivAt g (deriv g 0) 0 := (hg.differentiableAt (by norm_num)).hasDerivAt
  have hl : HasDerivWithinAt g 0 (Ioc (-ε) 0) 0 :=
    (hasDerivWithinAt_const 0 _ (0 : ℝ)).congr hleft (hleft hl₀)
  have hz : deriv g 0 = 0 :=
    hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc _ _ _ hl₀) |>.symm.trans
      (hl.derivWithin (uniqueDiffOn_Ioc _ _ _ hl₀))
  have hDL : EqOn (deriv g) (fun _ => 0) (Ioc (-ε) 0) := by
    intro x hx
    by_cases he : x = 0
    · subst x
      exact hz
    have hx' : x ∈ Ioo (-ε) 0 := ⟨hx.1,lt_of_le_of_ne hx.2 he⟩
    have heq : g =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℝ)) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx') (fun _ hw => hleft ⟨hw.1,hw.2.le⟩)
    rw [heq.deriv_eq,deriv_const]
  have hDR : EqOn (deriv g) (fun x => 12*x-12*x^2) (Ico 0 ε) := by
    intro x hx
    by_cases he : x = 0
    · subst x
      simpa using hz
    have hx' : x ∈ Ioo 0 ε := ⟨lt_of_le_of_ne hx.1 (Ne.symm he),hx.2⟩
    have heq : g =ᶠ[𝓝 x] seamPolynomial :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx') (fun _ hw => hright ⟨hw.1.le,hw.2⟩)
    rw [heq.deriv_eq,(seamPolynomial_derivative x).deriv]
  have hg' := hg.derivWithin (m := 1) (by norm_num)
  have hd' : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 :=
    (hg'.differentiableAt (by norm_num)).hasDerivAt
  have hdL := (hasDerivWithinAt_const 0 (Ioc (-ε) 0) (0 : ℝ)).congr hDL (hDL hl₀)
  have hdR := seamPolynomial_second_at_zero.hasDerivWithinAt.congr hDR (hDR hr₀)
  have heL : deriv (deriv g) 0 = 0 :=
    (hd'.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc _ _ _ hl₀)).symm.trans
      (hdL.derivWithin (uniqueDiffOn_Ioc _ _ _ hl₀))
  have heR : deriv (deriv g) 0 = 12 :=
    (hd'.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ico _ _ _ hr₀)).symm.trans
      (hdR.derivWithin (uniqueDiffOn_Ico _ _ _ hr₀))
  linarith

end Poincare4D.A9X
