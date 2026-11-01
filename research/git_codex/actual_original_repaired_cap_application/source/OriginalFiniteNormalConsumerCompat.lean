import OriginalFiniteNormalTargetCompat
import RelativeNormalMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRelativeFiniteNormalRegularization
open Set Function Filter Metric Topology
open scoped ContDiff

theorem exact_relative_normal_consumer : relativeFiniteNormalRegularizationTarget :=
  relativeFiniteNormalRegularizationTarget_holds

/-- Expanded primitive consumer; original boundary/feet gluing must still
supply these actual h0/beta values, not a successful finite regular field. -/
theorem expanded_relative_normal_consumer
    (h0 : ℂ → ℂ) (beta : ℂ → ℝ)
    (hh : ContDiff ℝ ∞ h0) (hb : ContDiff ℝ ∞ beta)
    (hbeta : ∀ z,0≤beta z ∧ beta z≤1)
    (K : Set ℂ) (hK : IsCompact K)
    (hprotected : ∀ z∈K,beta z=0 → h0 z≠0)
    (epsilon : ℝ) (hepsilon : 0<epsilon) :
    ∃ v : ℂ, ‖v‖<epsilon ∧
      ContDiff ℝ ∞ (fieldPerturbation h0 beta v) ∧
      (∀ z,beta z=0 → fieldPerturbation h0 beta v z=h0 z) ∧
      (∀ z,dist (fieldPerturbation h0 beta v z) (h0 z)≤‖v‖ ∧
        dist (fieldPerturbation h0 beta v z) (h0 z)<epsilon) ∧
      (∀ z∈K,fieldPerturbation h0 beta v z=0 →
        (fderiv ℝ (fieldPerturbation h0 beta v) z).toLinearMap.det≠0) ∧
      {z | z∈K ∧ h0 z-beta z • v=0}.Finite := by
  exact relativeFiniteNormalRegularizationTarget_holds h0 beta hh hb hbeta K hK hprotected
    epsilon hepsilon

end Poincare4D.ActualRelativeFiniteNormalRegularization
#print axioms Poincare4D.ActualRelativeFiniteNormalRegularization.expanded_relative_normal_consumer
