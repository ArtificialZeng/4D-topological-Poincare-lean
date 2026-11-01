import UnitCommonOrientationTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapCommonOrientation
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ActualUnitCapNativeBottomCoordinates ActualFramingCoordinateNaturality

/-- Only connected interval topology and an actual continuous NONZERO real
function. No winding or favorable sign defines the orientation. -/
lemma continuous_nonzero_positive_iff (f : Arc → ℝ) (hf : Continuous f)
    (hn : ∀ u,f u≠0) (u : Arc) : 0<f u ↔ 0<f (0 : Arc) := by
  have hc : IsPreconnected (univ : Set Arc) := by
    let : PreconnectedSpace Arc := Subtype.preconnectedSpace
      (show IsPreconnected (Icc (0 : ℝ) 1) from isPreconnected_Icc)
    exact isPreconnected_univ
  constructor
  · intro hu
    by_contra h0
    obtain ⟨z,_hz,hz0⟩ := hc.intermediate_value (mem_univ (0 : Arc)) (mem_univ u)
      hf.continuousOn ⟨le_of_not_gt h0,hu.le⟩
    exact hn z hz0
  · intro h0
    by_contra hu
    obtain ⟨z,_hz,hz0⟩ := hc.intermediate_value (mem_univ u) (mem_univ (0 : Arc))
      hf.continuousOn ⟨le_of_not_gt hu,h0.le⟩
    exact hn z hz0

lemma orientation_const_of_actual_det (T : Arc → ℂ ≃L[ℝ]ℂ)
    (hc : Continuous (fun u : Arc=>LinearMap.det (T u : ℂ→ₗ[ℝ]ℂ)))
    (hn : ∀ u,LinearMap.det (T u : ℂ→ₗ[ℝ]ℂ)≠0) (u : Arc) :
    orientationSign (T u)=orientationSign (T (0 : Arc)) := by
  have hi := continuous_nonzero_positive_iff
    (fun u : Arc=>LinearMap.det (T u : ℂ→ₗ[ℝ]ℂ)) hc hn u
  unfold orientationSign
  by_cases hu : 0<LinearMap.det (T u : ℂ→ₗ[ℝ]ℂ)
  · rw [ite_eq_left hu,ite_eq_left (hi.mp hu)]
  · rw [ite_eq_right hu,ite_eq_right (fun h=>hu (hi.mpr h))]

lemma actual_sign_cases (A : ℂ ≃L[ℝ]ℂ) : orientationSign A=1 ∨ orientationSign A= -1 := by
  unfold orientationSign
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
end Poincare4D.ActualUnitCapCommonOrientation
#print axioms Poincare4D.ActualUnitCapCommonOrientation.orientation_const_of_actual_det
