import FullOpenEdgeAssembly
import OneCornerUpperJoinBridge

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

theorem quotient_class_ne_zero_of_range_eq (D D' : WholeWhitneyCollar.Plane →L[ℝ] VFour)
    (hR : D.range = D'.range) (w : VFour)
    (h : (Submodule.Quotient.mk w : VFour ⧸ D'.range) ≠ 0) :
    (Submodule.Quotient.mk w : VFour ⧸ D.range) ≠ 0 := by
  intro hh
  apply h
  apply (Submodule.Quotient.mk_eq_zero D'.range).mpr
  rw [←hR]
  exact (Submodule.Quotient.mk_eq_zero D.range).mp hh

variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}

/-- The ONE same original-tube vector field works over every open piece of
the actual upper complete edge. The whole normal TWO-plane is never
asserted to have one-dimensional quotient image. -/
theorem actual_complete_upper_quarter_class
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    {t : ℝ} (ht : (0,t) ∈ edgeRibbonDomain E.edges.width E.edges.F.width) :
    (Submodule.Quotient.mk
      (tangentSpaceCast (𝓡∂ 4) (normalSlice Q S b (γR t)) (E.edges.upper.map (0,t))
        (tubeCoordinateLift Q S b (γR t) (normalQuarterTurn (E.edges.F.V.normal t)))) :
      TangentSpace (𝓡∂ 4) (E.edges.upper.map (0,t)) ⧸
        (mfderiv planeModel (𝓡∂ 4) E.edges.upper.map (0,t)).range) ≠ 0 := by
  have hbase : E.edges.upper.map (0,t) = normalSlice Q S b (γR t) := E.edges.upper.edge t ht.2
  have ht0 : 0 < t := by linarith [ht.2.1,E.edges.F.width_pos]
  have ht1 : t < 1 := by linarith [ht.2.2,E.edges.F.width_pos]
  have hj := four_actual_joins_upper_normal_classes O T Q S a b A E.edges.F
  change (Submodule.Quotient.mk
    (tubeCoordinateLift Q S b (γR t) (normalQuarterTurn (E.edges.F.V.normal t))) :
      VFour ⧸ (mfderiv planeModel (𝓡∂ 4) E.edges.upper.map (0,t)).range) ≠ 0
  by_cases h0 : t < 3*E.edges.F.width/4
  · have htime : t ∈ Ioo (-E.edges.F.width) E.edges.F.width := by
      constructor <;> linarith [E.edges.F.width_pos]
    have hd := E.upper_open.mfderiv_zero
      (show (0,t) ∈ edgeZeroOpen E.edges.width E.edges.F.width from ⟨ht,h0⟩)
    have hN := E.edges.F.V.start (t:=t) (by linarith [E.edges.F.width_small])
    apply quotient_class_ne_zero_of_range_eq _ _ (congrArg (fun D => D.range) hd)
    rw [hN]
    exact hj.2.2.1 t htime
  by_cases h1 : 1-3*E.edges.F.width/4 < t
  · have htime : 1-t ∈ Ioo (-E.edges.F.width) E.edges.F.width := by
      constructor <;> linarith [E.edges.F.width_pos]
    have hd := E.upper_open.mfderiv_one
      (show (0,t) ∈ edgeOneOpen E.edges.width E.edges.F.width from ⟨ht,h1⟩)
    have hN := E.edges.F.V.finish (t:=t) (by linarith [E.edges.F.width_small])
    apply quotient_class_ne_zero_of_range_eq _ _ (congrArg (fun D => D.range) hd)
    rw [hN]
    exact hj.2.2.2 t htime
  · have hm : t ∈ Ioo (E.edges.F.width/2) (1-E.edges.F.width/2) := by
      constructor <;> linarith [E.edges.F.width_pos]
    have hd := E.upper_open.mfderiv_middle
      (show (0,t) ∈ edgeMiddleOpen E.edges.width E.edges.F.width from ⟨ht,hm⟩)
    apply quotient_class_ne_zero_of_range_eq _ _ (congrArg (fun D => D.range) hd)
    exact actual_ribbon_normal_quarter_class E.edges.F.V (A.arcs.leftExtension 0) t

/-- Same true upper normal class over the whole collar, on every trimmed
edge point. The actual base equality follows from the old arc equations. -/
theorem actual_whole_trimmed_upper_quarter_class
    (W : OpenWholeCollar O T Q S a b E)
    {t : ℝ} (ht : (0,t) ∈ edgeRibbonDomain E.edges.width E.edges.F.width) :
    (Submodule.Quotient.mk
      (tangentSpaceCast (𝓡∂ 4) (normalSlice Q S b (γR t)) (W.collar.map (upper t))
        (tubeCoordinateLift Q S b (γR t) (normalQuarterTurn (E.edges.F.V.normal t)))) :
      TangentSpace (𝓡∂ 4) (W.collar.map (upper t)) ⧸
        (mfderiv planeModel (𝓡∂ 4) W.collar.map (upper t)).range) ≠ 0 := by
  have hcc : t ∈ Icc (0:ℝ) 1 := by
    constructor <;> linarith [ht.2.1,ht.2.2,E.edges.F.width_pos]
  have hbase : normalSlice Q S b (γR t) = W.collar.map (upper t) :=
    (E.edges.F.right_arc t).trans (W.collar.right t hcc).symm
  have hmem : upper t ∈ upperPatch E.edges.width E.edges.F.width :=
    ⟨(0,t),ht,(ribbon_sources_edge t).2⟩
  have hd := mfderiv_eq_of_open_eqOn (edge_patches_open _ _).2 W.upper hmem
  have hf := (E.edges.upper.smooth (0,t) ht).contMDiffAt
    ((edgeRibbonDomain E.edges.width E.edges.F.width).isOpen.mem_nhds ht)
  have hR : (mfderiv planeModel (𝓡∂ 4) W.collar.map (upper t)).range =
      (mfderiv planeModel (𝓡∂ 4) E.edges.upper.map (0,t)).range := by
    rw [hd,←(ribbon_sources_edge t).2]
    exact upper_source_derivative_range _ _ hf
  change (Submodule.Quotient.mk
    (tubeCoordinateLift Q S b (γR t) (normalQuarterTurn (E.edges.F.V.normal t))) :
      VFour ⧸ (mfderiv planeModel (𝓡∂ 4) W.collar.map (upper t)).range) ≠ 0
  exact quotient_class_ne_zero_of_range_eq _ _ hR _ (actual_complete_upper_quarter_class E ht)

/-- C1's actual corner germs extend the SAME upper field over every point
of the whole open upper edge; this helper keeps that producer explicit. -/
theorem actual_whole_upper_quarter_class_of_germs
    (W : OpenWholeCollar O T Q S a b E) (hG : FourCornerGerms W)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (Submodule.Quotient.mk
      (tangentSpaceCast (𝓡∂ 4) (normalSlice Q S b (γR t)) (W.collar.map (upper t))
        (tubeCoordinateLift Q S b (γR t) (normalQuarterTurn (E.edges.F.V.normal t)))) :
      TangentSpace (𝓡∂ 4) (W.collar.map (upper t)) ⧸
        (mfderiv planeModel (𝓡∂ 4) W.collar.map (upper t)).range) ≠ 0 := by
  have hcc : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have hbase : normalSlice Q S b (γR t) = W.collar.map (upper t) :=
    (E.edges.F.right_arc t).trans (W.collar.right t hcc).symm
  have hj := four_actual_joins_upper_normal_classes O T Q S a b A E.edges.F
  change (Submodule.Quotient.mk
    (tubeCoordinateLift Q S b (γR t) (normalQuarterTurn (E.edges.F.V.normal t))) :
      VFour ⧸ (mfderiv planeModel (𝓡∂ 4) W.collar.map (upper t)).range) ≠ 0
  by_cases h0 : t < E.edges.F.width/8
  · have htime : t ∈ Ioo (-E.edges.F.width) E.edges.F.width := by
      constructor <;> linarith [ht.1,E.edges.F.width_pos]
    have hR := actual_upper_collar_range_of_germ W hcc _ (hG.upper_zero t ht.1 h0)
    apply quotient_class_ne_zero_of_range_eq _ _ hR
    rw [E.edges.F.V.start (t:=t) (by linarith [E.edges.F.width_small])]
    exact hj.2.2.1 t htime
  by_cases h1 : 1-t < E.edges.F.width/8
  · have htime : 1-t ∈ Ioo (-E.edges.F.width) E.edges.F.width := by
      constructor <;> linarith [ht.2,E.edges.F.width_pos]
    have hR := actual_upper_collar_range_of_germ W hcc _ (hG.upper_one t (by linarith [ht.2]) h1)
    apply quotient_class_ne_zero_of_range_eq _ _ hR
    rw [E.edges.F.V.finish (t:=t) (by linarith [E.edges.F.width_small])]
    exact hj.2.2.2 t htime
  · have hdomain : (0,t) ∈ edgeRibbonDomain E.edges.width E.edges.F.width := by
      constructor
      · constructor <;> linarith [E.edges.width_pos]
      · constructor <;> linarith [E.edges.F.width_pos]
    exact actual_whole_trimmed_upper_quarter_class W hdomain

end Poincare4D.ActualOpenEdgeWhitney
#print axioms Poincare4D.ActualOpenEdgeWhitney.actual_whole_upper_quarter_class_of_germs
