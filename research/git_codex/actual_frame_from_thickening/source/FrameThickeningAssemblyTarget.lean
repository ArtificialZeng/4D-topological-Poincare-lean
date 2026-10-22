import FrameThickeningBranch
import GlobalPlumbingConsumers

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFrameFromThickening
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualGlobalPlumbingCompatibility ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing ActualFinitePlumbingRooms
open OriginalRawGenericWhitneyFilling

/-- Prescribed signed change; no arbitrary newly chosen shear. -/
def canonicalChange (σ : Bool) : TriangularChange where
  A := 0
  B := KinkyPlumbing.planeTwist σ
  Lambda := (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr (KinkyPlumbing.planeTwist σ)
  formula := by intro u w; simp

/-- G is conditional on exact actual endpoint laws, supplied later by CLI4's K.
Both the free map and final map must be replaced by THIS F. -/
def actualNormalizedPacketFromEndpointsTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ)
    (P : IsolatedDoublePointPacket d S) (G : CompatiblePlumbingData d S P)
    (ε : ℝ) (hε : 0 < ε) (σ : P.representatives → Bool) (F : ℂ × ℂ → X)
    (hFd : ContMDiffOn (IPlane.prod IPlane) JFour ∞ F (G.Omega ×ˢ ball (0 : ℂ) G.rho))
    (hF0 : ∀ z ∈ G.Omega, F (z,0) = d z)
    (hFr : ∀ p ∈ G.Omega ×ˢ ball (0 : ℂ) G.rho,
      Injective (mfderiv (IPlane.prod IPlane) JFour F p))
    (hleft : ∀ (i : P.representatives) (p : ℂ × ℂ), p ∈ closedPolydisk ε →
      F (i.val.val.1+p.1,p.2) = H0 (P.normal_form i) ((canonicalChange (σ i)).Lambda p))
    (hright : ∀ (i : P.representatives) (p : ℂ × ℂ), p ∈ closedPolydisk ε →
      F (i.val.val.2+p.1,p.2) = H1 (P.normal_form i) ((canonicalChange (σ i)).Lambda p)),
    ∃ G' : CompatiblePlumbingData d S P,
      G'.H = F ∧ G'.jets.free.H = F ∧
      G'.Omega = G.Omega ∩ G.jets.free.Omega ∧
      G'.jets.free.Omega = G.Omega ∩ G.jets.free.Omega ∧
      G'.rho = min G.rho (ε/2) ∧ G'.jets.free.rho = min G.rho (ε/2) ∧
      G'.delta = min G.delta (ε/2) ∧ G'.jets.rooms = G.jets.rooms ∧
      (∀ i, (G'.jets.left i).change = canonicalChange (σ i)) ∧
      (∀ i, (G'.jets.right i).change = canonicalChange (σ i)) ∧
      ∀ i, plumbingTransition (G'.jets.left i).change (G'.jets.right i).change =
        KinkyPlumbing.signedSwap (σ i)

end Poincare4D.ActualFrameFromThickening
