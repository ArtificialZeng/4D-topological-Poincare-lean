import SameGAnnularJetTarget
import AnnularCompactTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGSupportedAmbientCollar
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualAnnularNormalJetIsotopy
open ActualAnnularCompactSupportedIsotopy

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Genuine supported ambient motion on the SAME original manifold.  The
initial fibre retains the actual normal operator, with no framing contraction. -/
structure SameGSupportedAmbientCollar (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (R : MarkedBoundaryRefinement cap g C c β a S) (U : Set X)
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U) where
  coordinate : AnnularCompactSupportedData Dov.coordinates
    (markedBoundaryAnnulus Dov.placed.placed.child.delta)
    Dov.placed.placed.child.radius (sphere (0:ℂ) 1)
    (Dov.tube.base ×ˢ ball (0:ℂ) Dov.tube.radius)
  sigma : ℝ
  sigma_pos : 0<sigma
  sigma_lt_child : sigma<Dov.placed.placed.child.radius
  sigma_le_coordinate : sigma≤coordinate.sigma
  H : ℝ → Diffeomorph JFour JFour X X ∞
  joint_forward : ContMDiff (𝓘(ℝ,ℝ).prod JFour) JFour ∞
    (fun q : ℝ × X => H q.1 q.2)
  joint_inverse : ContMDiff (𝓘(ℝ,ℝ).prod JFour) JFour ∞
    (fun q : ℝ × X => (H q.1).symm q.2)
  initial : H 0=Diffeomorph.refl JFour X ∞
  support : Set X
  support_compact : IsCompact support
  support_in_U : support⊆U
  outside_support : ∀ t : ℝ,
    EqOn (H t) id supportᶜ ∧ EqOn (H t).symm id supportᶜ
  chart_conjugation : ∀ (t : ℝ) (p : ℂ × ℂ),
    p∈Dov.tube.base ×ˢ ball (0:ℂ) Dov.tube.radius →
    H t (G.H p)=G.H (coordinate.Phi t p)
  fixed_capcircle : ∀ (t : ℝ) (theta : ℂ),theta∈sphere (0:ℂ) 1 →
    H t (cap theta)=cap theta
  inverse_fixed_capcircle : ∀ (t : ℝ) (theta : ℂ),theta∈sphere (0:ℂ) 1 →
    (H t).symm (cap theta)=cap theta
  tracking : ∀ (t : ℝ),t∈Icc (0:ℝ) 1 →
    ∀ (theta : ℂ),theta∈sphere (0:ℂ) 1 →
    ∀ (w : ℂ),w∈closedBall (0:ℂ) sigma →
    H t (G.H (fibreNormalJet Dov.coordinates (theta,w)))=
      G.H (annularJetFamily Dov.coordinates (t,(theta,w)))
  terminal : ∀ (theta : ℂ),theta∈sphere (0:ℂ) 1 →
    ∀ (w : ℂ),w∈closedBall (0:ℂ) sigma →
    H 1 (G.H (fibreNormalJet Dov.coordinates (theta,w)))=
      markedBoundaryPhysical c β (theta,w)

/-- Only the original SAME-G overlap and retained map identity are inputs.
The supported coordinate and ambient families and all equations are outputs. -/
def sameGSupportedAmbientCollarTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (_hfree : G.jets.free.H=G.H)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c β a)
    (R : MarkedBoundaryRefinement cap g C c β a S) (U : Set X)
    (Dov : SameGMarkedOverlap cap g C P G c β a S R U),
    Nonempty (SameGSupportedAmbientCollar cap g C P G c β a S R U Dov)

end Poincare4D.ActualSameGSupportedAmbientCollar
#print axioms Poincare4D.ActualSameGSupportedAmbientCollar.sameGSupportedAmbientCollarTarget
