import UnitRatioScalarCore
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCircleRatioExcision
open Set Function Filter Metric Topology unitInterval
open scoped Manifold ContDiff Classical
open ActualIntegerFramingObstruction RectangleRadialExcision ActualOriginalBoundaryRatioExcision
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitCapPrescribedSection
open ActualOriginalSameCapBoundaryFrame ActualUnitCapRelativeNormalMatching
open ActualWhitneyBoundaryFraming ActualNormalQuotientBundle
open ActualUnitCapNativeBottomCoordinates ActualUnitCapCircleRatioTrace

/-- Interim helper only. Final Main supplies the actual old/current ratio
factory, so ell and the whole positive clock are not final success inputs. -/
theorem unitCircleRatioExcisionChosen_of_ratio (hRatio : unitCircleRatioChosenTarget) :
    unitCircleRatioExcisionChosenTarget := by
  intro X _ _ _ _ cap hc c theta0 beta a U E m caller M Dold L Sec Match tau h0 h1 b hb rho hbot hs
  obtain ⟨D⟩ := hRatio X cap hc c theta0 beta a U E m caller M Dold L Sec Match
  have hk : 1≤2*Real.pi/L.P.epsilon := by
    apply (le_div_iff₀ L.P.positive).mpr
    nlinarith [L.P.below_quarter,Real.two_le_pi]
  have ht : ∀ q : frontier rectangle,∀ hq : q.val.re∈Icc (0 : ℝ) 1,
      q.val.im=0 → rho q=D.ell ⟨q.val.re,hq⟩ := by
    intro q hq hi
    exact (hbot q hq hi).trans (D.ell_value ⟨q.val.re,hq⟩).symm
  exact unitCircleScalarRatioExcisionTarget_holds tau h0 h1 b hb D.ell rho
    (actualRatio M Dold L Sec Match) (bottomTheta L 0) (2*Real.pi/L.P.epsilon)
    hk D.ell_zero D.ell_one ht hs D.cover_path
end Poincare4D.ActualUnitCircleRatioExcision
#print axioms Poincare4D.ActualUnitCircleRatioExcision.unitCircleRatioExcisionChosen_of_ratio
