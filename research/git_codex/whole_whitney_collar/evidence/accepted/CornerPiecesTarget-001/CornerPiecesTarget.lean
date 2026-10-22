import CornerSourceCoordinates

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.WholeWhitneyCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open PrescribedLocalCornerPatch PrescribedCornerNormalFrame
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- Actual predecessor geometry, explicitly a LOCAL piece, never a whole
collar certificate. The frame is the old normal quotient basis, not a Whitney
section or its extension. The full original patch radius is preserved. -/
structure CornerPiece (p : X) (A B : ℝ→X) (source : Plane→Plane) where
  chart : ActualCornerChart O T Q S a b p
  radius : ℝ
  radius_pos : 0<radius
  map : Plane→X
  patch : PrescribedPatchData O T Q S a b chart A B radius map
  frame : ContinuousNormalFrameOn map (openSquare radius)
  width : ℝ
  width_pos : 0<width
  width_le_radius : width≤radius
  width_le_eighth : width≤1/8
  source_image_open : IsOpen (source '' openSquare width)

/-- Strong original extension facts are available in C4's retained NETWORK,
but are not silently inferred from its weaker closed-interval pair record.
No corner patch/frame is an input of this leaf. -/
def twoCornerPiecesTarget : Prop :=
  ∀ (A : TubeArcData O T Q S a b), Injective A.arcs.leftExtension → Injective A.arcs.rightExtension →
    (∀ t, Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t)) →
    (∀ t, Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.rightExtension t)) →
    Nonempty (CornerPiece O T Q S a b (normalSlice O T a A.u₀)
      A.arcs.leftExtension A.arcs.rightExtension cornerSourceZero) ∧
    Nonempty (CornerPiece O T Q S a b (normalSlice O T a A.u₁)
      (fun t=>A.arcs.leftExtension (1-t)) (fun t=>A.arcs.rightExtension (1-t)) cornerSourceOne)

end Poincare4D.WholeWhitneyCollar
