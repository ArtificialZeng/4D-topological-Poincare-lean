import OriginalOpenEdgeFinal

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOpenEdgeWhitney
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart PrescribedLocalCornerPatch
open OpenEqOnWhitneyCollar ActualCornerCollarGerms
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)


/-- Expanded literal ORIGINAL frozen raw consumer, without abbreviating the target. -/
theorem expanded_original_open_edge_line :
∀ A : TubeArcData O T Q S a b,
    ∃ (γL γR : ℝ → CellBoundary 3),
      (∀ t, normalSlice O T a (γL t) = A.arcs.leftExtension t) ∧
      (∀ t, normalSlice Q S b (γR t) = A.arcs.rightExtension t) ∧
      ∃ C : WholeCollar O T Q S a b A,
        ∀ t ∈ Ioo (0 : ℝ) 1,
          let DL := mfderiv planeModel (𝓡∂ 4) C.map (diam t)
          let PL := originalSheetTangent O T a (γL t)
          let DU := mfderiv planeModel (𝓡∂ 4) C.map (upper t)
          let PU := originalSheetTangent Q S b (γR t)
          (DL.range ⊓ PL = ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t 1)) ∧
          Module.finrank ℝ (quotientSheetImage DL PL) = 1 ∧
          (DU.range ⊓ PU = ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.rightExtension t 1)) ∧
          Module.finrank ℝ (quotientSheetImage DU PU) = 1 := by
  exact originalOpenEdgeLineTarget_holds O T Q S a b

/-- Expanded stronger raw consumer; no successful framing or germ input. -/
theorem expanded_original_open_edge_geometry :
∀ A : TubeArcData O T Q S a b,
    ∃ (γL γR : ℝ → CellBoundary 3)
      (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
      (W : OpenWholeCollar O T Q S a b E),
      (∀ t, normalSlice O T a (γL t) = A.arcs.leftExtension t) ∧
      (∀ t, normalSlice Q S b (γR t) = A.arcs.rightExtension t) ∧
      Continuous (fun t : ℝ =>
        (⟨normalSlice Q S b (γR t),tubeCoordinateLift Q S b (γR t)
          (normalQuarterTurn (E.edges.F.V.normal t))⟩ : TangentBundle (𝓡∂ 4) X)) ∧
      ∀ t ∈ Ioo (0:ℝ) 1,
        let DL := mfderiv planeModel (𝓡∂ 4) W.collar.map (diam t)
        let PL := originalSheetTangent O T a (γL t)
        let DU := mfderiv planeModel (𝓡∂ 4) W.collar.map (upper t)
        let PU := originalSheetTangent Q S b (γR t)
        (DL.range ⊓ PL = ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t 1)) ∧
        Module.finrank ℝ (quotientSheetImage DL PL) = 1 ∧
        (DU.range ⊓ PU = ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.rightExtension t 1)) ∧
        Module.finrank ℝ (quotientSheetImage DU PU) = 1 ∧
        (Submodule.Quotient.mk
          (tangentSpaceCast (𝓡∂ 4) (normalSlice Q S b (γR t)) (W.collar.map (upper t))
            (tubeCoordinateLift Q S b (γR t) (normalQuarterTurn (E.edges.F.V.normal t)))) :
            TangentSpace (𝓡∂ 4) (W.collar.map (upper t)) ⧸ DU.range) ≠ 0 := by
  exact originalOpenEdgeGeometryTarget_holds O T Q S a b

end Poincare4D.ActualOpenEdgeWhitney
#print axioms Poincare4D.ActualOpenEdgeWhitney.expanded_original_open_edge_line
#print axioms Poincare4D.ActualOpenEdgeWhitney.expanded_original_open_edge_geometry
