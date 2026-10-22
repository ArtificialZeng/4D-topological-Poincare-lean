import CanonicalLowerAdapter

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLowerWhitneyRepresentative
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open OpenEqOnWhitneyCollar ActualOpenEdgeWhitney
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- Actual original-tube integration of the explicit generic canonical
sphere producer. This intermediate theorem retains that producer as an
honest named premise; the FINAL raw theorem must supply its real proof. -/
theorem lower_representative_of_canonical_sphere_producer
    (hcanon : CanonicalSphereArcNormal.canonicalSphereArcNormalTarget) :
    actualLowerWhitneyRepresentativeTarget O T Q S a b := by
  intro A γL γR E W
  obtain ⟨ν,hcont,hformula,hindep⟩ := hcanon γL
    (actual_ribbon_curve_smooth E.edges.F.P) (same_original_left_gamma_regular A E)
  have htrans : ∀ t ∈ Icc (0:ℝ) 1,
      ν t ∉ ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γL t 1) := by
    intro t ht
    exact not_mem_span_of_pair_independent _ _ (hindep t ht)
  exact ⟨ν,hcont,canonical_source_normal_of_ambient_formula γL ν hformula,htrans,
    actual_lower_native_lift_continuous O T a γL ν hcont,
    fun t ht => actual_whole_lower_class_of_transverse_sphere_field A E W ν htrans ht⟩

end Poincare4D.ActualLowerWhitneyRepresentative
#print axioms Poincare4D.ActualLowerWhitneyRepresentative.lower_representative_of_canonical_sphere_producer
