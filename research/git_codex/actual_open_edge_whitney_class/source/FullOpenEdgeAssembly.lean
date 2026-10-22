import WholeCornerRangeTransport
import CornerGermTarget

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
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}

/-- Exact final range/line assembly from C1's actual four-germ output.
This is an intermediate consumer, not a claim that its explicit producer
premise has been discharged. The original raw target has no such premise. -/
theorem actual_whole_open_edge_lines_of_germs
    (W : OpenWholeCollar O T Q S a b E) (hG : FourCornerGerms W)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (let DL := mfderiv planeModel (𝓡∂ 4) W.collar.map (diam t)
     let LL := originalSheetTangent O T a (γL t)
     DL.range ⊓ LL = ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t 1) ∧
       Module.finrank ℝ (quotientSheetImage DL LL) = 1) ∧
    (let DU := mfderiv planeModel (𝓡∂ 4) W.collar.map (upper t)
     let LU := originalSheetTangent Q S b (γR t)
     DU.range ⊓ LU = ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.rightExtension t 1) ∧
       Module.finrank ℝ (quotientSheetImage DU LU) = 1) := by
  have hcc : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have hj := four_actual_join_sheet_lines O T Q S a b A E.edges.F
  by_cases h0 : t < E.edges.F.width/8
  · have htime : t ∈ Ioo (-E.edges.F.width) E.edges.F.width := by
      constructor <;> linarith [ht.1,E.edges.F.width_pos]
    have hRL := actual_lower_collar_range_of_germ W hcc _ (hG.lower_zero t ht.1 h0)
    have hRU := actual_upper_collar_range_of_germ W hcc _ (hG.upper_zero t ht.1 h0)
    have hl := actual_join_old_arc_line E.edges.F.zeroLower _ A.arcs.leftExtension
      E.edges.F.left_arc htime (hj.1 t htime)
    have hu := actual_join_old_arc_line E.edges.F.zeroUpper _ A.arcs.rightExtension
      E.edges.F.right_arc htime (hj.2.1 t htime)
    exact ⟨old_arc_line_of_range_eq _ _ _ _ hRL hl,old_arc_line_of_range_eq _ _ _ _ hRU hu⟩
  by_cases h1 : 1-t < E.edges.F.width/8
  · have htime : 1-t ∈ Ioo (-E.edges.F.width) E.edges.F.width := by
      constructor <;> linarith [ht.2,E.edges.F.width_pos]
    have hRL := actual_lower_collar_range_of_germ W hcc _ (hG.lower_one t (by linarith [ht.2]) h1)
    have hRU := actual_upper_collar_range_of_germ W hcc _ (hG.upper_one t (by linarith [ht.2]) h1)
    have hl := actual_join_old_arc_line E.edges.F.oneLower _ A.arcs.leftExtension
      E.edges.F.left_arc htime (hj.2.2.1 t htime)
    have hu := actual_join_old_arc_line E.edges.F.oneUpper _ A.arcs.rightExtension
      E.edges.F.right_arc htime (hj.2.2.2 t htime)
    exact ⟨old_arc_line_of_range_eq _ _ _ _ hRL hl,old_arc_line_of_range_eq _ _ _ _ hRU hu⟩
  · have hdomain : (0,t) ∈ edgeRibbonDomain E.edges.width E.edges.F.width := by
      constructor
      · constructor <;> linarith [E.edges.width_pos]
      · constructor <;> linarith [E.edges.F.width_pos]
    exact actual_whole_trimmed_edge_lines A W hdomain

end Poincare4D.ActualOpenEdgeWhitney
#print axioms Poincare4D.ActualOpenEdgeWhitney.actual_whole_open_edge_lines_of_germs
