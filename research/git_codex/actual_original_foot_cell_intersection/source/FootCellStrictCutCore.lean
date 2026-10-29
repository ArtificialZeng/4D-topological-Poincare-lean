import FootCellAttachmentTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFootCell
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualDoublePointPlumbing
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing ActualOriginalClosedMixedPairs
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S : Set ℂ} {F : FullDiskNormalFamily d S}
  {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
  {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}
  (E : FullFootNormalData F e N center r coordRadius right) (K : FootProductReparam E)

structure StrictNormalCut where
  delta : ℝ
  pos : 0<delta
  lt : delta<K.radius
  bound : ∀ w∈closedBall (0:ℂ) delta,‖centerNormal E w‖<r
  domain : cutSource K delta⊆K.base ×ˢ ball (0:ℂ) K.radius

omit [T2Space X] in
theorem produce_strict_normal_cut : Nonempty (StrictNormalCut E K) := by
  let M := ‖(centerNormal E).toContinuousLinearMap‖+1
  have hM : 0<M := by dsimp [M];positivity
  let delta := min (K.radius/2) (r/(2*M))
  have hDelta : 0<delta := lt_min (half_pos K.radius_pos) (div_pos E.room.radius_pos (by positivity))
  have hLt : delta<K.radius := (min_le_left _ _).trans_lt (half_lt_self K.radius_pos)
  have hBound : ∀ w∈closedBall (0:ℂ) delta,‖centerNormal E w‖<r := by
    intro w hw
    have hw' : ‖w‖≤delta := by simpa [mem_closedBall,dist_eq_norm] using hw
    have hOp : ‖(centerNormal E).toContinuousLinearMap‖<M := by dsimp [M];linarith
    calc
      ‖centerNormal E w‖≤‖(centerNormal E).toContinuousLinearMap‖*‖w‖ :=
        (centerNormal E).toContinuousLinearMap.le_opNorm w
      _ ≤ M*delta := mul_le_mul hOp.le hw' (norm_nonneg _) hM.le
      _ ≤ M*(r/(2*M)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le
      _ = r/2 := by field_simp
      _ < r := half_lt_self E.room.radius_pos
  exact ⟨⟨delta,hDelta,hLt,hBound,fun _ hp => ⟨hp.1,
    (mem_ball_zero_iff).mpr ((mem_closedBall_zero_iff.mp hp.2).trans_lt hLt)⟩⟩⟩

end Poincare4D.ActualOriginalFootCell
#print axioms Poincare4D.ActualOriginalFootCell.produce_strict_normal_cut
