import ConvexJetControl
import GlobalPlumbingMix

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualConvexJetControl
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion

/-- Exact same original compact-jet raw target, not an assumed successful room. -/
theorem exact_raw_uniform_convex_jet : uniformConvexJetTarget := uniformConvexJetTarget_holds

/-- The ACTUAL C×C coordinate derivative type used by the original plumbing
branch. Original derivative fields only need continuity on their actual chart
room; no desired convex-rank premise survives in this consumer. -/
theorem actual_plumbing_jet_ball
    (J₀ J₁ : ℂ → (Ambient →L[ℝ] Ambient)) (O : Set ℂ) (hO : IsOpen O)
    (x : ℂ) (hx : x∈O) (h₀ : ContinuousOn J₀ O) (h₁ : ContinuousOn J₁ O)
    (hmatch : J₀ x=J₁ x) (hactual : (J₀ x).IsInvertible) :
    ∃ r : ℝ, 0<r ∧ Metric.ball x r⊆O ∧
      ∀ z ∈ Metric.ball x r, ∀ t ∈ Icc (0:ℝ) 1,
        ((1-t) • J₀ z + t • J₁ z).IsInvertible := by
  exact uniform_convex_jet_ball J₀ J₁ O hO x hx h₀ h₁ hmatch hactual

/-- For an actual invertible original branch shear Lambda and its original
coordinate jet J, equality at the genuine source center produces a uniform
room for EVERY source-cutoff value. No chart is reselected. -/
theorem actual_branch_shear_uniform_room
    (J : ℂ → (Ambient →L[ℝ] Ambient))
    (T : ActualGlobalPlumbingCompatibility.TriangularChange)
    (O : Set ℂ) (hO : IsOpen O) (x : ℂ) (hx : x∈O)
    (hJ : ContinuousOn J O) (hcenter : J x = T.Lambda.toContinuousLinearMap) :
    ∃ r : ℝ, 0<r ∧ Metric.ball x r⊆O ∧
      ∀ z ∈ Metric.ball x r, ∀ t ∈ Icc (0:ℝ) 1,
        ((1-t) • J z + t • T.Lambda.toContinuousLinearMap).IsInvertible := by
  apply actual_plumbing_jet_ball J (fun _=>T.Lambda.toContinuousLinearMap) O hO x hx hJ
    continuousOn_const hcenter
  rw [hcenter]
  exact ContinuousLinearMap.isInvertible_equiv

end Poincare4D.ActualConvexJetControl
#print axioms Poincare4D.ActualConvexJetControl.exact_raw_uniform_convex_jet
#print axioms Poincare4D.ActualConvexJetControl.actual_plumbing_jet_ball
#print axioms Poincare4D.ActualConvexJetControl.actual_branch_shear_uniform_room
