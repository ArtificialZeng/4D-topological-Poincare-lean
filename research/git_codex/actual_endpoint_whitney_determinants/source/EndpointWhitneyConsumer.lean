import EndpointWhitneyFinal

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualEndpointWhitneyDeterminants
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart PrescribedCornerNormalFrame
open OpenEqOnWhitneyCollar ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualOneCornerLowerCoefficient
open ActualZeroCornerLowerDeterminant ActualZeroCornerSignConstancy
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}


/-- Fully expanded exact raw consumer: no independent-pair, continuity,
near-corner sign, or successful comparison certificate is an input. -/
theorem expanded_endpoint_whitney_determinants :
  ∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E),
    0 < endpointRoom E ∧ endpointDelta E 0 ≠ 0 ∧ endpointDelta E 1 ≠ 0 ∧
    ContinuousOn (endpointDelta E) (Ico 0 (endpointRoom E)) ∧
    ContinuousOn (endpointDelta E) (Ioc (1-endpointRoom E) 1) ∧
    (∀ t ∈ Ico 0 (endpointRoom E), 0 < endpointDelta E t * endpointDelta E 0) ∧
    (∀ t ∈ Ioc (1-endpointRoom E) 1, 0 < endpointDelta E t * endpointDelta E 1) ∧
    (SingleSignPositiveCorners W ↔ endpointDelta E 0 * endpointDelta E 1 < 0) :=
  endpointWhitneyDeterminantsTarget_holds

/-- Original A-only consumer reuses the existing actual open-edge producer,
keeping its same chosen sphere curves, same native tubes and whole collar. -/
theorem original_endpoint_whitney_determinants (A : TubeArcData O T Q S a b) :
    ∃ (γL γR : ℝ → CellBoundary 3)
      (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
      (W : OpenWholeCollar O T Q S a b E),
      (∀ t, normalSlice O T a (γL t) = A.arcs.leftExtension t) ∧
      (∀ t, normalSlice Q S b (γR t) = A.arcs.rightExtension t) ∧
      0 < endpointRoom E ∧ endpointDelta E 0 ≠ 0 ∧ endpointDelta E 1 ≠ 0 ∧
      ContinuousOn (endpointDelta E) (Ico 0 (endpointRoom E)) ∧
      ContinuousOn (endpointDelta E) (Ioc (1-endpointRoom E) 1) ∧
      (∀ t ∈ Ico 0 (endpointRoom E), 0 < endpointDelta E t * endpointDelta E 0) ∧
      (∀ t ∈ Ioc (1-endpointRoom E) 1, 0 < endpointDelta E t * endpointDelta E 1) ∧
      (SingleSignPositiveCorners W ↔ endpointDelta E 0 * endpointDelta E 1 < 0) := by
  obtain ⟨γL,γR,E,W,hleft,hright,_hupper,_hgeometry⟩ :=
    originalOpenEdgeGeometryTarget_holds O T Q S a b A
  exact ⟨γL,γR,E,W,hleft,hright,endpointWhitneyDeterminantsTarget_holds A γL γR E W⟩

/-- Direct SAME-W consumer for whole-boundary gluing. The only sign input is
the visible inequality at the literal original intersections 0 and 1. -/
theorem positive_corners_of_opposite_endpoint_determinants
    {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
    (W : OpenWholeCollar O T Q S a b E)
    (hopposite : endpointDelta E 0 * endpointDelta E 1 < 0) :
    ∃ σ : ℝ, (σ=1 ∨ σ= -1) ∧
      (∀ (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hs : t < E.edges.F.width/8),
        ∃ c : ℝ, 0<c ∧ σ • canonicalLowerClass W t ht = c • zeroCornerLowerClass W t ht hs) ∧
      (∀ (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hs : 1-t < E.edges.F.width/8),
        ∃ c : ℝ, 0<c ∧ σ • canonicalLowerClass W t ht = c • oneCornerLowerClass W t ht hs) :=
  (actual_single_sign_iff_opposite_endpoint_determinants W).mpr hopposite

end Poincare4D.ActualEndpointWhitneyDeterminants
#print axioms Poincare4D.ActualEndpointWhitneyDeterminants.original_endpoint_whitney_determinants
#print axioms Poincare4D.ActualEndpointWhitneyDeterminants.positive_corners_of_opposite_endpoint_determinants
