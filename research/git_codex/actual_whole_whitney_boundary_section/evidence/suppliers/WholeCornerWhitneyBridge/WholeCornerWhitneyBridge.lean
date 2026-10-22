import WholeUpperNormalClass

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOpenEdgeWhitney
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart PrescribedLocalCornerPatch PrescribedCornerNormalFrame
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

/-- The original prescribed zero-corner column is homotopic, through TRUE
nonzero normal classes of the SAME WHOLE collar, to the chosen whole upper
representative. All base casts connect explicitly proved equal points. -/
theorem actual_whole_zero_upper_corner_blend_of_germs
    (W : OpenWholeCollar O T Q S a b E) (hG : FourCornerGerms W)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hsmall : t < E.edges.F.width/8) (s : ℝ) :
    let htime : t ∈ Ioo (-E.edges.F.width) E.edges.F.width :=
      ⟨by linarith [ht.1,E.edges.F.width_pos],by linarith [E.edges.F.width_pos]⟩
    (Submodule.Quotient.mk
      ((1-s) • (tangentSpaceCast (𝓡∂ 4) (E.edges.F.C₀.map (0,t)) (W.collar.map (upper t))
        (actualNormalVector O T Q S a b E.edges.F.C₀.chart
          A.arcs.leftExtension A.arcs.rightExtension E.edges.F.C₀.map E.edges.F.C₀.patch
            ⟨(0,t),zero_upper_corner_axis_mem O T Q S a b A E.edges.F htime⟩ 1)) +
       s • (tangentSpaceCast (𝓡∂ 4) (normalSlice Q S b (γR t)) (W.collar.map (upper t))
        (tubeCoordinateLift Q S b (γR t) (normalQuarterTurn (E.edges.F.V.normal t))))) :
      TangentSpace (𝓡∂ 4) (W.collar.map (upper t)) ⧸
        (mfderiv planeModel (𝓡∂ 4) W.collar.map (upper t)).range) ≠ 0 := by
  dsimp only
  have htime : t ∈ Ioo (-E.edges.F.width) E.edges.F.width := by
    constructor <;> linarith [ht.1,E.edges.F.width_pos]
  have hcc : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have hR := actual_upper_collar_range_of_germ W hcc _ (hG.upper_zero t ht.1 hsmall)
  have htC : |t| ≤ E.edges.F.C₀.radius := by
    rw [abs_of_pos ht.1]
    linarith [E.edges.F.width_zero,E.edges.F.C₀.width_le_radius,E.edges.F.C₀.width_pos]
  have hbasecorner : E.edges.F.C₀.map (0,t) = W.collar.map (upper t) :=
    (E.edges.F.C₀.patch.second_edge t htC).trans (W.collar.right t hcc).symm
  have hbasetube : normalSlice Q S b (γR t) = W.collar.map (upper t) :=
    (E.edges.F.right_arc t).trans (W.collar.right t hcc).symm
  have hN := E.edges.F.V.start (t:=t) (by linarith [E.edges.F.width_small])
  rw [hN]
  apply quotient_class_ne_zero_of_range_eq _ _ hR
  exact original_zero_upper_corner_blend O T Q S a b A E.edges.F htime s

/-- Mirrored actual whole-collar comparison, using the literal reversed
one-corner source and its column 1. This asserts no winding-zero extension. -/
theorem actual_whole_one_upper_corner_blend_of_germs
    (W : OpenWholeCollar O T Q S a b E) (hG : FourCornerGerms W)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hsmall : 1-t < E.edges.F.width/8) (s : ℝ) :
    let htime : 1-t ∈ Ioo (-E.edges.F.width) E.edges.F.width :=
      ⟨by linarith [ht.2,E.edges.F.width_pos],by linarith [E.edges.F.width_pos]⟩
    (Submodule.Quotient.mk
      ((1-s) • (tangentSpaceCast (𝓡∂ 4) (E.edges.F.C₁.map (0,1-t)) (W.collar.map (upper t))
        (actualNormalVector O T Q S a b E.edges.F.C₁.chart
          (fun σ => A.arcs.leftExtension (1-σ)) (fun σ => A.arcs.rightExtension (1-σ))
          E.edges.F.C₁.map E.edges.F.C₁.patch
            ⟨(0,1-t),one_upper_corner_axis_mem O T Q S a b A E.edges.F htime⟩ 1)) +
       s • (tangentSpaceCast (𝓡∂ 4) (normalSlice Q S b (γR t)) (W.collar.map (upper t))
        (tubeCoordinateLift Q S b (γR t) (normalQuarterTurn (E.edges.F.V.normal t))))) :
      TangentSpace (𝓡∂ 4) (W.collar.map (upper t)) ⧸
        (mfderiv planeModel (𝓡∂ 4) W.collar.map (upper t)).range) ≠ 0 := by
  dsimp only
  have htime : 1-t ∈ Ioo (-E.edges.F.width) E.edges.F.width := by
    constructor <;> linarith [ht.2,E.edges.F.width_pos]
  have hcc : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
  have hR := actual_upper_collar_range_of_germ W hcc _ (hG.upper_one t (by linarith [ht.2]) hsmall)
  have htC : |1-t| ≤ E.edges.F.C₁.radius := by
    rw [abs_of_pos (by linarith [ht.2])]
    linarith [E.edges.F.width_one,E.edges.F.C₁.width_le_radius,E.edges.F.C₁.width_pos]
  have hedge : E.edges.F.C₁.map (0,1-t) = A.arcs.rightExtension t := by
    simpa only [sub_sub_cancel] using E.edges.F.C₁.patch.second_edge (1-t) htC
  have hbasecorner : E.edges.F.C₁.map (0,1-t) = W.collar.map (upper t) :=
    hedge.trans (W.collar.right t hcc).symm
  have hbasetube : normalSlice Q S b (γR t) = W.collar.map (upper t) :=
    (E.edges.F.right_arc t).trans (W.collar.right t hcc).symm
  have hN := E.edges.F.V.finish (t:=t) (by linarith [E.edges.F.width_small])
  rw [hN]
  apply quotient_class_ne_zero_of_range_eq _ _ hR
  exact original_one_upper_corner_blend O T Q S a b A E.edges.F htime s

end Poincare4D.ActualOpenEdgeWhitney
#print axioms Poincare4D.ActualOpenEdgeWhitney.actual_whole_zero_upper_corner_blend_of_germs
#print axioms Poincare4D.ActualOpenEdgeWhitney.actual_whole_one_upper_corner_blend_of_germs
