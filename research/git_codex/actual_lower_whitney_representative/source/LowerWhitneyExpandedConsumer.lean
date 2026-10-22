import LowerWhitneyFinal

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


/-- Full exact frozen raw consumer, no target-name abbreviation. -/
theorem expanded_actual_lower_whitney_representative :
∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E),
    ∃ ν : (t : ℝ) → TangentSpace 𝓘(ℝ,E2) (γL t),
      Continuous (fun t : ℝ => (⟨γL t,ν t⟩ : TangentBundle 𝓘(ℝ,E2) (CellBoundary 3))) ∧
      CanonicalSourceNormal γL ν ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        ν t ∉ ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γL t 1)) ∧
      Continuous (fun t : ℝ =>
        (⟨normalSlice O T a (γL t),lowerNativeLift O T a γL ν t⟩ : TangentBundle (𝓡∂ 4) X)) ∧
      ∀ t ∈ Ioo (0:ℝ) 1,
        (Submodule.Quotient.mk
          (tangentSpaceCast (𝓡∂ 4) (normalSlice O T a (γL t)) (W.collar.map (diam t))
            (lowerNativeLift O T a γL ν t)) :
          TangentSpace (𝓡∂ 4) (W.collar.map (diam t)) ⧸
            (mfderiv planeModel (𝓡∂ 4) W.collar.map (diam t)).range) ≠ 0 := by
  exact actualLowerWhitneyRepresentativeTarget_holds O T Q S a b

end Poincare4D.ActualLowerWhitneyRepresentative
#print axioms Poincare4D.ActualLowerWhitneyRepresentative.expanded_actual_lower_whitney_representative
