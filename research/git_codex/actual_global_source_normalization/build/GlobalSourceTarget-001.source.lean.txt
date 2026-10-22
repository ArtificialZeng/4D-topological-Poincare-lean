import RawOrientedConsumers
import PlumbingPastingBumps
noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualGlobalSourceNormalization
open ActualGlobalPlumbingCompatibility ActualTriangularPlumbingIsotopy ActualSupportedPlumbingIsotopy
open ActualGlobalPlumbingPasting ManifoldRelativeImmersion ActualImmersionSelfPairs
open OriginalRawGenericWhitneyFilling ActualDoublePointPlumbing
abbrev Ambient := ℂ × ℂ

def shift (c : ℂ) (p : Ambient) : Ambient := (c+p.1,p.2)

def originalRoom {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}
    (G : CompatiblePlumbingData d S P) : Set Ambient :=
  Metric.ball (0:ℂ) G.delta ×ˢ Metric.ball (0:ℂ) G.rho

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}

def branchChange (G : CompatiblePlumbingData d S P) (k : BranchLabel P) : TriangularChange :=
  if k.2 then (G.jets.right k.1).change else (G.jets.left k.1).change

def branchMap (P : IsolatedDoublePointPacket d S) (k : BranchLabel P) : Ambient → X :=
  if k.2 then H1 (P.normal_form k.1) else H0 (P.normal_form k.1)

def originalDomain (G : CompatiblePlumbingData d S P) : Set Ambient :=
  G.Omega ×ˢ Metric.ball (0:ℂ) G.rho

def movedMap (G : CompatiblePlumbingData d S P) (K : ℝ → (Ambient ≃ₘ[ℝ] Ambient))
    (t : ℝ) (p : Ambient) : X := G.H (K t p)

structure SourceAssembly (G : CompatiblePlumbingData d S P) (ε : ℝ)
    (N : ∀ k : BranchLabel P, SourceNormalization (branchChange G k) (originalRoom G) ε) where
  K : ℝ → (Ambient ≃ₘ[ℝ] Ambient)
  smooth : ContDiff ℝ ∞ (fun q : ℝ × Ambient => K q.1 q.2)
  smooth_inv : ContDiff ℝ ∞ (fun q : ℝ × Ambient => (K q.1).symm q.2)
  initial_eq : K 0 = Diffeomorph.refl 𝓘(ℝ,Ambient) Ambient ∞
  room_eq : ∀ k t p, p ∈ originalRoom G →
    K t (shift (branchCenter k) p) = shift (branchCenter k) ((N k).Psi t p)
  room_inv_eq : ∀ k t p, p ∈ originalRoom G →
    (K t).symm (shift (branchCenter k) p) = shift (branchCenter k) (((N k).Psi t).symm p)
  Q : Set Ambient
  compact_Q : IsCompact Q
  Q_sub : Q ⊆ originalDomain G ∩ (interior S ×ˢ (univ : Set ℂ))
  outside : ∀ t, EqOn (K t) id Qᶜ ∧ EqOn (K t).symm id Qᶜ
  axis : ∀ t z, K t (z,0) = (z,0) ∧ (K t).symm (z,0) = (z,0)
  frontier_fixed : ∀ t z, z ∈ frontier S → ∀ w : ℂ,
    K t (z,w) = (z,w) ∧ (K t).symm (z,w) = (z,w)
  preserves : ∀ t, MapsTo (K t) (originalDomain G) (originalDomain G) ∧
    MapsTo (K t).symm (originalDomain G) (originalDomain G)

structure GlobalNormalization (G : CompatiblePlumbingData d S P) (ε : ℝ)
    (N : ∀ k : BranchLabel P, SourceNormalization (branchChange G k) (originalRoom G) ε)
    extends SourceAssembly G ε N where
  moved_smooth : ∀ t, ContMDiffOn (IPlane.prod IPlane) JFour ∞ (movedMap G K t) (originalDomain G)
  moved_rank : ∀ t p, p ∈ originalDomain G → Injective
    (mfderiv (IPlane.prod IPlane) JFour (movedMap G K t) p)
  moved_axis : ∀ t z, z ∈ G.Omega → movedMap G K t (z,0) = d z
  moved_frontier : ∀ t z, z ∈ frontier S → ∀ w : ℂ, movedMap G K t (z,w) = G.H (z,w)
  branch_eq : ∀ k t, t ∈ Icc (0:ℝ) 1 → ∀ p, p ∈ (N k).V →
    movedMap G K t (shift (branchCenter k) p) = branchMap P k (triangularPath (branchChange G k) t p)
  endpoint : ∀ k p, p ∈ ActualSupportedPlumbingIsotopy.closedPolydisk ε →
    movedMap G K 1 (shift (branchCenter k) p) =
      branchMap P k (p.1,reflection (branchChange G k) p.2)

def actualGlobalSourceNormalizationTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (P : IsolatedDoublePointPacket d S)
    (G : CompatiblePlumbingData d S P),
    ∃ ε > 0, ∃ N : ∀ k : BranchLabel P,
      SourceNormalization (branchChange G k) (originalRoom G) ε,
      Nonempty (GlobalNormalization G ε N)
end Poincare4D.ActualGlobalSourceNormalization
