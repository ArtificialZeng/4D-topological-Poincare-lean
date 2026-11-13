import SmoothStageTargets
import HalfCollarTarget
import JunctionTarget
noncomputable section
open Set Metric
namespace Poincare4D.SmoothStageLead.Rev
open ThreeStageSmoothAtlas

def regularizedDepth (D l : ℝ) : ℝ := Real.sqrt (D^2 + l^2)

theorem regularizedDepth_core (D : ℝ) (hD : 0 ≤ D) : regularizedDepth D 0 = D := by
  simp [regularizedDepth, Real.sqrt_sq_eq_abs, abs_of_nonneg hD]

theorem proposed_core_trace (D : ℝ) (hD : 0 ≤ D) (σ t : ℝ) :
    smoothWeight (regularizedDepth D 0) σ = smoothWeight D σ ∧
    smoothGraph (regularizedDepth D 0) t = smoothGraph D t := by
  rw [regularizedDepth_core D hD]
  exact ⟨rfl, rfl⟩

theorem regularizedDepth_outside (D l : ℝ) (hl : 0 < l) :
    0 < regularizedDepth D l := by
  apply Real.sqrt_pos.2
  nlinarith [sq_nonneg D]

/-- Totalized division means the junction weight formula itself needs a separate
    zero-depth trace branch where lambda is zero. -/
theorem junction_weight_at_zero_depth (j : Bool) (q : ℂ × ℂ) (hq : q.1.im = 0) :
    jWeight j q = 1 := by
  simp [jWeight, hq]

/-- A literal unit Lipschitz bound in the regularization parameter is false
    already for the scalar smoothWeight used by the proposed formula. -/
theorem weight_unit_bound_fails :
    |smoothWeight (3/32) (1/16) - smoothWeight 0 (1/16)| > |(3/32 : ℝ) - 0| := by
  norm_num [smoothWeight, BoundaryPeriodicLocal.gap,
    GlobalSelfPlumbing.portRadius, GlobalSelfPlumbing.normalRadius]
#print axioms weight_unit_bound_fails
#print axioms proposed_core_trace
#print axioms regularizedDepth_outside
#print axioms junction_weight_at_zero_depth
end Poincare4D.SmoothStageLead.Rev
