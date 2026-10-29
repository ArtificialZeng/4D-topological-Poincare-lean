import NormalizedMarkedComparisonTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualMarkedComparisonPhysicalRoom
open Set Metric Function Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The genuine common physical room fields of the exact normalized marked comparison. -/
structure MarkedComparisonRoom (cap : ℂ → X) (P : IsolatedDoublePointPacket cap disk)
    (G : CompatiblePlumbingData cap disk P)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) where
  room : Set (ℂ × ℂ)
  room_open : IsOpen room
  collarRadius : ℝ
  collarRadius_pos : 0<collarRadius
  whole_circle_room : ∀ u : Circle, ball ((u:ℂ),0) collarRadius ⊆ room
  source_valid : room ⊆ G.Omega ×ˢ ball (0:ℂ) G.rho
  chart_valid : ∀ p∈room, G.H p∈c.target
  room_smooth : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G.H p)) room

/-- Only actual inputs retained by the full comparison raw; no room, sign, inverse or smooth-composite success premise. -/
def markedComparisonRoomTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (P : IsolatedDoublePointPacket cap disk)
    (G : CompatiblePlumbingData cap disk P)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ)
    (_M : MarkedBoundaryFrame cap c β)
    (_hsource : ∀ u : Circle, ((u:ℂ),β)∈c.source),
    Nonempty (MarkedComparisonRoom cap P G c)

end Poincare4D.ActualMarkedComparisonPhysicalRoom
#print axioms Poincare4D.ActualMarkedComparisonPhysicalRoom.markedComparisonRoomTarget
