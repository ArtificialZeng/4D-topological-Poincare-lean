import A9XActualCore3
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.A9X
open Thm51Rows34.R2

private def realFirst : FourSpace →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)

private def realSecond : FourSpace →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)

private def imaginaryFirst : FourSpace →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)

private def imaginaryDifference : FourSpace →L[ℝ] ℝ :=
  imaginaryFirst - Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)

private theorem linearKernel (L : ℂ →L[ℝ] ℝ) :
    ∃ v : ℂ, v ≠ 0 ∧ L v = 0 := by
  by_cases h₁ : L 1 = 0
  · exact ⟨1,one_ne_zero,h₁⟩
  · let v : ℂ := L Complex.I • (1 : ℂ) - L 1 • Complex.I
    have hn : v ≠ 0 := by
      intro h
      apply h₁
      have he := congrArg Complex.im h
      simpa only [v,Complex.sub_im,Complex.smul_im,Complex.one_im,smul_eq_mul,mul_zero,
        Complex.I_im,mul_one,zero_sub,Complex.zero_im,neg_eq_zero] using he
    refine ⟨v,hn,?_⟩
    change L (L Complex.I • (1 : ℂ) - L 1 • Complex.I) = 0
    rw [map_sub,map_smul,map_smul]
    change L Complex.I * L 1 - L 1 * L Complex.I = 0
    ring

/-- A rank-two differentiable parametrization cannot land in the negative
generator's corner, where two real parts and one imaginary difference
all attain local extrema. -/
theorem rawCorner_excludes_rank_two {f : ℂ → FourSpace} {p : ℂ}
    (hf : DifferentiableAt ℝ f p)
    (h₁ : IsLocalMax (fun z => (f z).1.re) p)
    (h₂ : IsLocalMax (fun z => (f z).2.re) p)
    (h₃ : IsLocalMin (fun z => (f z).1.im - (f z).2.im) p) :
    ¬ Function.Injective (fderiv ℝ f p) := by
  let D := fderiv ℝ f p
  have hD : HasFDerivAt f D p := hf.hasFDerivAt
  have h₁' : realFirst.comp D = 0 := by
    change IsLocalMax (realFirst ∘ f) p at h₁
    exact (realFirst.hasFDerivAt.comp p hD).fderiv.symm.trans h₁.fderiv_eq_zero
  have h₂' : realSecond.comp D = 0 := by
    change IsLocalMax (realSecond ∘ f) p at h₂
    exact (realSecond.hasFDerivAt.comp p hD).fderiv.symm.trans h₂.fderiv_eq_zero
  have h₃' : imaginaryDifference.comp D = 0 := by
    change IsLocalMin (imaginaryDifference ∘ f) p at h₃
    exact (imaginaryDifference.hasFDerivAt.comp p hD).fderiv.symm.trans h₃.fderiv_eq_zero
  obtain ⟨v,hv,hzero⟩ := linearKernel (imaginaryFirst.comp D)
  have hvr₁ : (D v).1.re = 0 := DFunLike.congr_fun h₁' v
  have hvr₂ : (D v).2.re = 0 := DFunLike.congr_fun h₂' v
  have hvi₁ : (D v).1.im = 0 := hzero
  have hdif : (D v).1.im - (D v).2.im = 0 := DFunLike.congr_fun h₃' v
  have hvi₂ : (D v).2.im = 0 := by linarith
  intro hi
  apply hv
  apply hi
  rw [map_zero]
  exact Prod.ext (Complex.ext hvr₁ hvi₁) (Complex.ext hvr₂ hvi₂)

end Poincare4D.A9X
