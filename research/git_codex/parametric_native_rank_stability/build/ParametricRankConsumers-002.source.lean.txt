import ParametricRankStability

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ParametricNativeRank
open ManifoldRelativeImmersion
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Scalar radius version directly used to constrain an actual Sard parameter. -/
theorem exists_pos_rank_parameter_radius
    (β : F→ℂ→X) (S : Set ℂ) (hS : IsCompact S)
    (hf : ∀ x∈S,ContMDiffAt (𝓘(ℝ,F).prod IPlane) JFour 1 (uncurry β) (0,x))
    (hi : ∀ x∈S,Injective (mfderiv IPlane JFour (β 0) x)) :
    ∃ ε : ℝ, 0<ε ∧ ∀ v : F, ‖v‖<ε →
      ∀ x∈S,Injective (mfderiv IPlane JFour (β v) x) := by
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp (parametric_rank_stability β S hS hf hi)
  exact ⟨ε,hε,fun v hv => h (by simpa only [dist_zero_right] using hv)⟩

/-- Exact raw contract, retaining its original class assumptions and all source points. -/
theorem exact_raw_rank_consumer [T2Space X] :
    parametricRankStabilityTarget (F:=F) (X:=X) :=
  parametricRankStabilityTarget_holds

end Poincare4D.ParametricNativeRank
#print axioms Poincare4D.ParametricNativeRank.exists_pos_rank_parameter_radius
#print axioms Poincare4D.ParametricNativeRank.exact_raw_rank_consumer
