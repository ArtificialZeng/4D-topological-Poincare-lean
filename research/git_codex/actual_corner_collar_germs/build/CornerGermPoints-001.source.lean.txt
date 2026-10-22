import CornerGermTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCornerCollarGerms
open ActualMatchedWhitneyCollar SmoothSignedWhitneyBoundaries PrescribedLocalCornerPatch
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar NormalTubeParallelTransversality ActualMorseSphereNormalFraming
open OpenEqOnWhitneyCollar
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

theorem zero_parameters_in_square {eta t : ℝ} (hp : 0<eta) (ht : 0<t) (hs : t<eta/8) :
    lowerJoinParameters false (0,t)∈openSquare (eta/16) ∧
    upperJoinParameters false (0,t)∈openSquare (eta/16) := by
  constructor <;> constructor <;> constructor <;>
    dsimp [lowerJoinParameters,upperJoinParameters,cornerTime,openSquare] <;> linarith

theorem one_parameters_in_square {eta t : ℝ} (hp : 0<eta) (ht : 0<1-t) (hs : 1-t<eta/8) :
    lowerJoinParameters true (0,t)∈openSquare (eta/16) ∧
    upperJoinParameters true (0,t)∈openSquare (eta/16) := by
  constructor <;> constructor <;> constructor <;>
    dsimp [lowerJoinParameters,upperJoinParameters,cornerTime,openSquare] <;> linarith

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ→CellBoundary 3}

theorem actual_zero_source_points (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    {t : ℝ} (ht : 0<t) (hs : t<E.edges.F.width/8) :
    lowerRibbonSource (0,t)∈zeroPatch E.edges.F.width ∧
    upperRibbonSource (0,t)∈zeroPatch E.edges.F.width ∧
    (0,t)∈joinOpen E.edges.F.zeroLower ∧ (0,t)∈joinOpen E.edges.F.zeroUpper := by
  have hi : t∈Icc (0:ℝ) 1 := ⟨ht.le,by linarith [E.edges.F.width_small]⟩
  have hc := corner_edge_zero hi hs
  have hj : cornerTime false t∈Ioo (-E.edges.F.width) E.edges.F.width := by
    change t∈Ioo (-E.edges.F.width) E.edges.F.width
    constructor <;> linarith [E.edges.F.width_pos]
  exact ⟨(ribbon_sources_edge t).1 ▸ hc.1,(ribbon_sources_edge t).2 ▸ hc.2,
    join_axis_in E.edges.F.zeroLower hj,join_axis_in E.edges.F.zeroUpper hj⟩

theorem actual_one_source_points (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    {t : ℝ} (ht : 0<1-t) (hs : 1-t<E.edges.F.width/8) :
    lowerRibbonSource (0,t)∈onePatch E.edges.F.width ∧
    upperRibbonSource (0,t)∈onePatch E.edges.F.width ∧
    (0,t)∈joinOpen E.edges.F.oneLower ∧ (0,t)∈joinOpen E.edges.F.oneUpper := by
  have hi : t∈Icc (0:ℝ) 1 := ⟨by linarith [E.edges.F.width_small],by linarith⟩
  have hc := corner_edge_one hi hs
  have hj : cornerTime true t∈Ioo (-E.edges.F.width) E.edges.F.width := by
    change 1-t∈Ioo (-E.edges.F.width) E.edges.F.width
    constructor <;> linarith [E.edges.F.width_pos]
  exact ⟨(ribbon_sources_edge t).1 ▸ hc.1,(ribbon_sources_edge t).2 ▸ hc.2,
    join_axis_in E.edges.F.oneLower hj,join_axis_in E.edges.F.oneUpper hj⟩

/-- A concrete admissible point on EVERY actual near-corner source.
This is compiled before the actual germ proofs; no interval is vacuous. -/
theorem actual_corner_source_nonvacuity (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    ∃t0 t1:ℝ,(0<t0 ∧ t0<E.edges.F.width/8) ∧
      (0<1-t1 ∧ 1-t1<E.edges.F.width/8) ∧
      ((0,t0)∈joinOpen E.edges.F.zeroLower ∧ (0,t0)∈joinOpen E.edges.F.zeroUpper) ∧
      ((0,t1)∈joinOpen E.edges.F.oneLower ∧ (0,t1)∈joinOpen E.edges.F.oneUpper) := by
  have h0 : 0<E.edges.F.width/16 := by linarith [E.edges.F.width_pos]
  have hs : E.edges.F.width/16<E.edges.F.width/8 := by linarith [E.edges.F.width_pos]
  have ho : 0<1-(1-E.edges.F.width/16) := by linarith
  have ht : 1-(1-E.edges.F.width/16)<E.edges.F.width/8 := by linarith
  exact ⟨E.edges.F.width/16,1-E.edges.F.width/16,⟨h0,hs⟩,⟨ho,ht⟩,
    (actual_zero_source_points E h0 hs).2.2,(actual_one_source_points E ho ht).2.2⟩

#print axioms actual_corner_source_nonvacuity
end Poincare4D.ActualCornerCollarGerms
