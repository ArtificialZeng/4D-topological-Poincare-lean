import ExplicitLensStrip
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped Topology ContDiff Manifold
namespace Poincare4D.ActualOriginalLensRoundRooms

def qDerivative (z : ℂ) : ℂ →L[ℝ] ℝ :=
  z.re • (-Complex.reCLM) + (1 - z.re) • Complex.reCLM

def sqrtDerivative (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (1 / (2 * Real.sqrt (lensQ z.re))) • qDerivative z

def inverseSqrtDerivative (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (-(Real.sqrt (lensQ z.re) ^ 2)⁻¹) • sqrtDerivative z

def stripDerivative (z : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    (((2 : ℝ) • Complex.reCLM).prod
      ((2 : ℝ) • sqrtDerivative z -
        ((4 * z.im) • inverseSqrtDerivative z +
          (Real.sqrt (lensQ z.re))⁻¹ • ((4 : ℝ) • Complex.imCLM))))

theorem hasFDerivAt_stripF {z : ℂ} (hz : z ∈ sourceStrip) :
    HasFDerivAt stripF (stripDerivative z) z := by
  have hre := Complex.reCLM.hasFDerivAt (x := z)
  have him := Complex.imCLM.hasFDerivAt (x := z)
  have hq : HasFDerivAt (fun w : ℂ => lensQ w.re) (qDerivative z) z := by
    convert hre.mul ((hasFDerivAt_const (1 : ℝ) z).sub hre) using 1
    · rfl
    · simp [qDerivative]
  have hs : HasFDerivAt (fun w : ℂ => Real.sqrt (lensQ w.re)) (sqrtDerivative z) z :=
    hq.sqrt (ne_of_gt (lensQ_pos hz))
  have hsi : HasFDerivAt (fun w : ℂ => (Real.sqrt (lensQ w.re))⁻¹)
      (inverseSqrtDerivative z) z :=
    (hasDerivAt_inv (ne_of_gt (Real.sqrt_pos.mpr (lensQ_pos hz)))).comp_hasFDerivAt z hs
  have hp := ((hre.const_mul 2).sub_const 1).prodMk
    ((hs.const_mul 2).sub ((him.const_mul 4).mul hsi))
  have hc := Complex.equivRealProdCLM.symm.hasFDerivAt.comp z hp
  convert hc using 1
  · funext w
    apply Complex.ext <;> simp [stripF, Complex.equivRealProdCLM_symm_apply, div_eq_mul_inv]
    by_cases hn : Real.sqrt (lensQ w.re) = 0
    · simp [hn]
    · left; field_simp
  · rfl

end Poincare4D.ActualOriginalLensRoundRooms
