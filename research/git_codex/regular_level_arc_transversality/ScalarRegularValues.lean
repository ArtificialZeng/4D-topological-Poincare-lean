import DifferentialGeometry.Analysis.Calculus.Sard
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.MetricSpace.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
namespace Poincare4D.RegularLevelArcTransversality

/-- Actual one-dimensional Sard: arbitrary close translated levels are
regular for the SAME scalar curve, with derivative nonvanishing everywhere. -/
theorem exists_close_scalar_regular_value {h:ℝ→ℝ}(hh:Differentiable ℝ h)
    (a:ℝ){ε:ℝ}(hε:0<ε) :
    ∃b:ℝ,|b-a|<ε ∧ ∀t:ℝ,h t=b → deriv h t≠0 := by
  have hdense := hh.dense_regular_values_of_finrank_eq rfl
  obtain ⟨b,hb,hba⟩ := hdense.exists_mem_open Metric.isOpen_ball
    ⟨a,Metric.mem_ball_self hε⟩
  refine ⟨b,by simpa only [Metric.mem_ball,Real.dist_eq] using hba,?_⟩
  intro t ht hz
  have hinj := (hb t ht).1
  have he : fderiv ℝ h t (1:ℝ)=fderiv ℝ h t (0:ℝ) := by
    simpa only [fderiv_apply_one_eq_deriv,map_zero] using hz
  exact one_ne_zero (hinj he)

end Poincare4D.RegularLevelArcTransversality
