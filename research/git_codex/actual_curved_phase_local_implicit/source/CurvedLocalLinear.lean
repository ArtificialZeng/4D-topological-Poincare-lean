import CurvedLocalTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCurvedPhaseLocalImplicit
open Set Function Filter Metric Topology
open scoped ContDiff
open ActualCurvedTorusPhaseReduction

def phaseJacobianInverse (beta : ℂ) : Plane →L[ℝ] Plane :=
  (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((1/2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (1/(2*beta.im)) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem phaseJacobian_isInvertible (beta : ℂ) (hb : beta.im ≠ 0) :
    (phaseJacobian beta).IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := phaseJacobianInverse beta)
  · apply ContinuousLinearMap.ext
    intro p
    apply Prod.ext
    · simp [phaseJacobian,phaseJacobianInverse]
    · simp [phaseJacobian,phaseJacobianInverse]
      field_simp
      ring
  · apply ContinuousLinearMap.ext
    intro p
    apply Prod.ext
    · simp [phaseJacobian,phaseJacobianInverse]
    · simp [phaseJacobian,phaseJacobianInverse]
      field_simp
      ring

/-- The true partial derivative of the actual joint phase, with epsilon fixed. -/
def phasePartial (beta : ℂ) (x : ℝ × Plane) : Plane →L[ℝ] Plane :=
  (fderiv ℝ (fun y : ℝ × Plane => phaseLift beta y.1 y.2) x).comp
    (ContinuousLinearMap.inr ℝ ℝ Plane)

theorem phasePartial_hasFDerivAt (beta : ℂ) (epsilon : ℝ) (p : Plane) :
    HasFDerivAt (phaseLift beta epsilon) (phasePartial beta (epsilon,p)) p := by
  have hi : HasFDerivAt (fun q : Plane => (epsilon,q))
      (ContinuousLinearMap.inr ℝ ℝ Plane) p := by
    exact (hasFDerivAt_const epsilon p).prodMk (hasFDerivAt_id p)
  exact ((phaseLift_joint_smooth beta).differentiable (by simp) (epsilon,p)).hasFDerivAt.comp p hi

theorem phasePartial_eq_fderiv (beta : ℂ) (epsilon : ℝ) (p : Plane) :
    phasePartial beta (epsilon,p) = fderiv ℝ (phaseLift beta epsilon) p :=
  (phasePartial_hasFDerivAt beta epsilon p).fderiv.symm

theorem phasePartial_base (beta : ℂ) :
    phasePartial beta (0,phaseBase) = phaseJacobian beta := by
  rw [phasePartial_eq_fderiv]
  exact (phaseLift_derivative beta).fderiv

theorem phasePartial_continuous (beta : ℂ) : Continuous (phasePartial beta) := by
  unfold phasePartial
  exact ((phaseLift_joint_smooth beta).continuous_fderiv (by simp)).clm_comp continuous_const

theorem phasePartial_regular_near (beta : ℂ) (hb : beta.im ≠ 0) :
    ∀ᶠ x : ℝ × Plane in 𝓝 (0,phaseBase), (phasePartial beta x).IsInvertible := by
  have h0 : (phasePartial beta (0,phaseBase)).IsInvertible := by
    rw [phasePartial_base]
    exact phaseJacobian_isInvertible beta hb
  exact (phasePartial_continuous beta).continuousAt.eventually h0.eventually_nhds
end Poincare4D.ActualCurvedPhaseLocalImplicit
