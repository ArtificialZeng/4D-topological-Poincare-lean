import OriginalStationarySourceTarget

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalStationarySourceChart
open ManifoldRelativeImmersion

/-- The genuine global affine change retaining the original unit-interval clock. -/
def stationaryClock : Diffeomorph 𝓘(ℝ,ℝ×ℝ) IPlane (ℝ×ℝ) ℂ ∞ where
  toEquiv :=
    { toFun := fun p => ⟨2*p.1-1,p.2⟩
      invFun := fun z => ((z.re+1)/2,z.im)
      left_inv := by
        intro p
        apply Prod.ext
        · change (2*p.1-1+1)/2=p.1
          ring
        · rfl
      right_inv := by
        intro z
        apply Complex.ext
        · change 2*((z.re+1)/2)-1=z.re
          ring
        · rfl }
  contMDiff_toFun := by
    apply ContDiff.contMDiff
    change ContDiff ℝ ∞ (fun p : ℝ×ℝ => Complex.equivRealProdCLM.symm (2*p.1-1,p.2))
    exact Complex.equivRealProdCLM.symm.contDiff.comp
      (((contDiff_const.mul contDiff_fst).sub contDiff_const).prodMk contDiff_snd)
  contMDiff_invFun := by
    apply ContDiff.contMDiff
    exact (((Complex.reCLM.contDiff).add contDiff_const).div_const 2).prodMk Complex.imCLM.contDiff

theorem stationaryClock_axis (t : ℝ) : stationaryClock (t,0) = ((2*t-1 : ℝ) : ℂ) := rfl

end Poincare4D.ActualOriginalStationarySourceChart
