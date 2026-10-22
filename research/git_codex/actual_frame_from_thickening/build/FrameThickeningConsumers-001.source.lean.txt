import FrameThickeningAssembly

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFrameFromThickening
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualGlobalPlumbingCompatibility ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing ActualFinitePlumbingRooms
open OriginalRawGenericWhitneyFilling

theorem expanded_native_frame_consumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S Ω : Set ℂ) (hΩ : IsOpen Ω) (hSΩ : S ⊆ Ω)
    (ρ : ℝ) (hρ : 0 < ρ) (F : (ℂ × ℂ) → X)
    (hFd : ContMDiffOn (IPlane.prod IPlane) JFour ∞ F (Ω ×ˢ ball (0 : ℂ) ρ))
    (hF0 : ∀ z ∈ Ω, F (z,0) = d z)
    (hFr : ∀ p ∈ Ω ×ˢ ball (0 : ℂ) ρ,
      Injective (mfderiv (IPlane.prod IPlane) JFour F p))
    (hdr : ∀ z ∈ Ω, Injective (mfderiv IPlane JFour d z))
    (hdi : ∀ z ∈ Ω, JFour.IsInteriorPoint (d z)),
    ∃ E : FreeImmersion d S,
      E.H = F ∧ E.Omega = Ω ∧ E.rho = ρ ∧
      ∀ (i : Fin 2) (z : ℂ) (hz : z ∈ Ω),
        E.v i z = tangentTransport (hF0 z hz)
          (mfderiv (IPlane.prod IPlane) JFour F (z,0) (0,Complex.basisOneI i)) :=
  actualFrameFromThickeningTarget_holds

theorem expanded_prescribed_branch_consumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (E : FreeImmersion d S)
    (x : ℂ) (δ ρ : ℝ) (hδ : 0 < δ) (hρ : 0 < ρ) (hρE : ρ ≤ E.rho)
    (hx : (fun u : ℂ => x+u) '' ball 0 δ ⊆ E.Omega)
    (localMap : (ℂ × ℂ) → X) (C : TriangularChange)
    (heq : ∀ u ∈ ball (0 : ℂ) δ, ∀ w ∈ ball (0 : ℂ) ρ,
      E.H (x+u,w) = localMap (C.Lambda (u,w))),
    ∃ B : BranchJet E.H d x localMap,
      B.change = C ∧ B.source_radius = δ ∧ B.normal_radius = ρ :=
  actualPrescribedBranchJetTarget_holds

theorem expanded_same_original_endpoint_consumer :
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
        KinkyPlumbing.signedSwap (σ i) :=
  actualNormalizedPacketFromEndpointsTarget_holds

end Poincare4D.ActualFrameFromThickening
