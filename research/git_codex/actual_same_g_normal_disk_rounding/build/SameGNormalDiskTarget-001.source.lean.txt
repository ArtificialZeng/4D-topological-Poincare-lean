import SameGAnnularJetMain
import NormalDiskRoundTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGNormalDiskRounding
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualAnnularNormalJetIsotopy
open ActualSameGAnnularJetRoom ActualContinuousNormalDiskRounding

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}

/-- The literal original circle operator, not a reselected normal frame. -/
def circleNormalBlock (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
    (θ : Circle) : ℂ →L[ℝ] ℂ := normalBlock Dov.coordinates (θ:ℂ)

/-- Entire closed round-disk parameter transport and actual SAME-G physical
embedding. TOP only: no smoothness at normal zero or Gamma equality asserted. -/
structure SameGNormalDiskRounding (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (R : MarkedBoundaryRefinement cap g C c β a S) (U : Set X)
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U) where
  rounding : ContinuousNormalDiskRounding (circleNormalBlock Dov)
  sigma : ℝ
  sigma_eq : sigma=Dov.tube.radius/2
  sigma_pos : 0<sigma
  sigma_lt : sigma<Dov.tube.radius
  parameter : (Circle × closedBall (0:ℂ) sigma) ≃ₜ (Circle × closedBall (0:ℂ) sigma)
  parameter_formula : ∀ p,
    parameter p=(p.1,rounding.disk sigma sigma_pos p.1 p.2)
  parameter_inverse_formula : ∀ p,
    parameter.symm p=(p.1,(rounding.disk sigma sigma_pos p.1).symm p.2)
  parameter_radial : ∀ p,
    (parameter p).2.val=radialRound (circleNormalBlock Dov p.1) p.2.val
  parameter_inverse_radial : ∀ p,
    (parameter.symm p).2.val=radialRound (circleNormalBlock Dov p.1).inverse p.2.val
  parameter_zero : ∀ θ : Circle,
    parameter (θ,⟨0,mem_closedBall_self sigma_pos.le⟩)=(θ,⟨0,mem_closedBall_self sigma_pos.le⟩)
  physical_closed_embedding : IsClosedEmbedding
    (fun p : Circle × closedBall (0:ℂ) sigma => G.H ((parameter p).1.val,(parameter p).2.val))
  physical_in_U : range
    (fun p : Circle × closedBall (0:ℂ) sigma => G.H ((parameter p).1.val,(parameter p).2.val)) ⊆ U
  physical_formula : ∀ p,
    G.H ((parameter p).1.val,(parameter p).2.val)=
      G.H (p.1.val,radialRound (circleNormalBlock Dov p.1) p.2.val)
  physical_zero : ∀ θ : Circle,
    G.H ((parameter (θ,⟨0,mem_closedBall_self sigma_pos.le⟩)).1.val,
      (parameter (θ,⟨0,mem_closedBall_self sigma_pos.le⟩)).2.val)=cap θ.val

def sameGNormalDiskRoundingTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (_hfree : G.jets.free.H=G.H)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (R : MarkedBoundaryRefinement cap g C c β a S) (U : Set X)
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U),
    Nonempty (SameGNormalDiskRounding cap g C P G c β a S R U Dov)

end Poincare4D.ActualSameGNormalDiskRounding
#print axioms Poincare4D.ActualSameGNormalDiskRounding.sameGNormalDiskRoundingTarget
