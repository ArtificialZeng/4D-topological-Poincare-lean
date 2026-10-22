import RawIntervalCornerFinal

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.RawIntervalCorner
open DifferentialGeometry.Topology Poincare4D.ActualSmoothMorseNormalProducts
open Poincare4D.NormalTubeParallelTransversality Poincare4D.WholeWhitneyCollar
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)
/-- Expanded raw consumer, with original types and no all-real rank/injectivity premises. -/
theorem original_raw_two_corner_pieces (A : TubeArcData O T Q S a b) :
    Nonempty (CornerPiece O T Q S a b (normalSlice O T a A.u₀)
      A.arcs.leftExtension A.arcs.rightExtension cornerSourceZero) ∧
    Nonempty (CornerPiece O T Q S a b (normalSlice O T a A.u₁)
      (fun t=>A.arcs.leftExtension (1-t)) (fun t=>A.arcs.rightExtension (1-t)) cornerSourceOne) :=
  rawIntervalCornerTarget_holds O T Q S a b A
end Poincare4D.RawIntervalCorner
