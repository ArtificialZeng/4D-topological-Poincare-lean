import OriginalUnitWholeCutConsumer
import AnnularJetTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGAnnularJetRoom
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualAnnularNormalJetIsotopy

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Actual native room and all-time physical collar from the SAME Xi/G/U.
The initial normal block is retained; no round-fibre or ambient extension claim. -/
structure SameGAnnularJetRoom (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (R : MarkedBoundaryRefinement cap g C c β a S) (U : Set X)
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U) where
  jet : AnnularNormalJetData Dov.coordinates
    (markedBoundaryAnnulus Dov.placed.placed.child.delta)
    Dov.placed.placed.child.radius (sphere (0:ℂ) 1)
    (Dov.tube.base ×ˢ ball (0:ℂ) Dov.tube.radius)
  physical_joint_smooth : ContMDiffOn 𝓘(ℝ,ℝ × (ℂ × ℂ)) JFour ∞
    (fun q => G.H (annularJetFamily Dov.coordinates q))
    (jet.room.time ×ˢ (jet.room.base ×ˢ ball (0:ℂ) jet.room.radius))
  physical_open_embedding : ∀ t∈jet.room.time, IsOpenEmbedding
    (fun p : jet.room.base ×ˢ ball (0:ℂ) jet.room.radius =>
      G.H (annularJetFamily Dov.coordinates (t,p.val)))
  physical_in_U : ∀ t∈jet.room.time, MapsTo
    (fun p => G.H (annularJetFamily Dov.coordinates (t,p)))
    (jet.room.base ×ˢ ball (0:ℂ) jet.room.radius) U
  physical_zero : ∀ t∈jet.room.time,∀ z∈jet.room.base,
    G.H (annularJetFamily Dov.coordinates (t,(z,0)))=cap z
  physical_initial : ∀ p∈jet.room.base ×ˢ ball (0:ℂ) jet.room.radius,
    G.H (annularJetFamily Dov.coordinates (0,p))=
      G.H (fibreNormalJet Dov.coordinates p)
  physical_terminal : ∀ p∈jet.room.base ×ˢ ball (0:ℂ) jet.room.radius,
    G.H (annularJetFamily Dov.coordinates (1,p))=markedBoundaryPhysical c β p

/-- Existing actual overlap and retained free-map identity are the only inputs;
successful jet families, normal blocks, uniform rooms or embeddings are outputs. -/
def sameGAnnularJetRoomTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (_hfree : G.jets.free.H=G.H)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (R : MarkedBoundaryRefinement cap g C c β a S) (U : Set X)
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U),
    Nonempty (SameGAnnularJetRoom cap g C P G c β a S R U Dov)

end Poincare4D.ActualSameGAnnularJetRoom
#print axioms Poincare4D.ActualSameGAnnularJetRoom.sameGAnnularJetRoomTarget
