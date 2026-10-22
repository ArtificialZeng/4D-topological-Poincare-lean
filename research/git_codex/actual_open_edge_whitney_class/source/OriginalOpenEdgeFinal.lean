import OriginalOpenEdgeGeometryTarget
import WholeCornerWhitneyBridge
import CornerGermMain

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

/-- RAW original A produces the SAME whole collar with its actual sheet
lines and continuously lifted upper prescribed normal classes. No successful
geometric output, corner germ, winding-zero or framing input is supplied. -/
theorem originalOpenEdgeGeometryTarget_holds : originalOpenEdgeGeometryTarget O T Q S a b := by
  intro A
  obtain ⟨γL,γR,⟨F⟩⟩ := original_raw_four_actual_joins O T Q S a b A
  obtain ⟨E,_⟩ := two_open_edges_from_four_joins O T Q S a b A F
  obtain ⟨W⟩ := two_open_edges_whole_collar O T Q S a b E
  have hG := actualCornerCollarGermsTarget_holds X r s O T Q S a b A γL γR E W
  refine ⟨γL,γR,E,W,E.edges.F.left_arc,E.edges.F.right_arc,
    actual_ribbon_quarter_lift_continuous E.edges.F.V,?_⟩
  intro t ht
  have hl := actual_whole_open_edge_lines_of_germs W hG ht
  exact ⟨hl.1.1,hl.1.2,hl.2.1,hl.2.2,actual_whole_upper_quarter_class_of_germs W hG ht⟩

/-- The ORIGINAL frozen raw target is discharged, with unchanged original
TubeArcData and polynomial-lens source. This is not a whole-boundary
framing/extension, embedded disk theorem, or Poincaré conclusion. -/
theorem originalOpenEdgeLineTarget_holds : originalOpenEdgeLineTarget O T Q S a b := by
  intro A
  obtain ⟨γL,γR,E,W,hL,hR,hcont,h⟩ := originalOpenEdgeGeometryTarget_holds O T Q S a b A
  refine ⟨γL,γR,hL,hR,W.collar,?_⟩
  intro t ht
  have hl := h t ht
  exact ⟨hl.1,hl.2.1,hl.2.2.1,hl.2.2.2.1⟩

/-- The actual selected collar satisfies the TWO prescribed old-corner
comparisons in its OWN quotient, with no unproved germ premise. -/
theorem actual_whole_corner_upper_comparisons
    (A : TubeArcData O T Q S a b) {γL γR : ℝ → CellBoundary 3}
    {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
    (W : OpenWholeCollar O T Q S a b E) :
    (∀ (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hsmall : t < E.edges.F.width/8) (s : ℝ),
      let htime : t ∈ Ioo (-E.edges.F.width) E.edges.F.width :=
        ⟨by linarith [ht.1,E.edges.F.width_pos],by linarith [E.edges.F.width_pos]⟩
      (Submodule.Quotient.mk
        ((1-s) • (tangentSpaceCast (𝓡∂ 4) (E.edges.F.C₀.map (0,t)) (W.collar.map (upper t))
          (PrescribedCornerNormalFrame.actualNormalVector O T Q S a b E.edges.F.C₀.chart
            A.arcs.leftExtension A.arcs.rightExtension E.edges.F.C₀.map E.edges.F.C₀.patch
              ⟨(0,t),zero_upper_corner_axis_mem O T Q S a b A E.edges.F htime⟩ 1)) +
         s • (tangentSpaceCast (𝓡∂ 4) (normalSlice Q S b (γR t)) (W.collar.map (upper t))
          (tubeCoordinateLift Q S b (γR t) (normalQuarterTurn (E.edges.F.V.normal t))))) :
        TangentSpace (𝓡∂ 4) (W.collar.map (upper t)) ⧸
          (mfderiv planeModel (𝓡∂ 4) W.collar.map (upper t)).range) ≠ 0) ∧
    (∀ (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hsmall : 1-t < E.edges.F.width/8) (s : ℝ),
      let htime : 1-t ∈ Ioo (-E.edges.F.width) E.edges.F.width :=
        ⟨by linarith [ht.2,E.edges.F.width_pos],by linarith [E.edges.F.width_pos]⟩
      (Submodule.Quotient.mk
        ((1-s) • (tangentSpaceCast (𝓡∂ 4) (E.edges.F.C₁.map (0,1-t)) (W.collar.map (upper t))
          (PrescribedCornerNormalFrame.actualNormalVector O T Q S a b E.edges.F.C₁.chart
            (fun σ => A.arcs.leftExtension (1-σ)) (fun σ => A.arcs.rightExtension (1-σ))
            E.edges.F.C₁.map E.edges.F.C₁.patch
              ⟨(0,1-t),one_upper_corner_axis_mem O T Q S a b A E.edges.F htime⟩ 1)) +
         s • (tangentSpaceCast (𝓡∂ 4) (normalSlice Q S b (γR t)) (W.collar.map (upper t))
          (tubeCoordinateLift Q S b (γR t) (normalQuarterTurn (E.edges.F.V.normal t))))) :
        TangentSpace (𝓡∂ 4) (W.collar.map (upper t)) ⧸
          (mfderiv planeModel (𝓡∂ 4) W.collar.map (upper t)).range) ≠ 0) := by
  have hG := actualCornerCollarGermsTarget_holds X r s O T Q S a b A γL γR E W
  exact ⟨fun t ht hs s => actual_whole_zero_upper_corner_blend_of_germs W hG ht hs s,
    fun t ht hs s => actual_whole_one_upper_corner_blend_of_germs W hG ht hs s⟩

end Poincare4D.ActualOpenEdgeWhitney
#print axioms Poincare4D.ActualOpenEdgeWhitney.originalOpenEdgeLineTarget_holds
#print axioms Poincare4D.ActualOpenEdgeWhitney.originalOpenEdgeGeometryTarget_holds
#print axioms Poincare4D.ActualOpenEdgeWhitney.actual_whole_corner_upper_comparisons
