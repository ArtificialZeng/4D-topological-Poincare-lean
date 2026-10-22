import GlobalPlumbingTarget
import NormalQuotientAlgebra
import ChartDerivativeFrame
import NormalBlockEquivalence

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFrameFromThickening
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualGlobalPlumbingCompatibility ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening

/-- Leaf F: exact native F, open source and radius, literal transported columns. -/
def actualFrameFromThickeningTarget : Prop :=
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
          (mfderiv (IPlane.prod IPlane) JFour F (z,0) (0,Complex.basisOneI i))

/-- Leaf B retains the prescribed C and the original positive radii.
Its exact local equality is an explicit intermediate input for CLI4 to supply. -/
def actualPrescribedBranchJetTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (E : FreeImmersion d S)
    (x : ℂ) (δ ρ : ℝ) (hδ : 0 < δ) (hρ : 0 < ρ) (hρE : ρ ≤ E.rho)
    (hx : (fun u : ℂ => x+u) '' ball 0 δ ⊆ E.Omega)
    (localMap : (ℂ × ℂ) → X) (C : TriangularChange)
    (heq : ∀ u ∈ ball (0 : ℂ) δ, ∀ w ∈ ball (0 : ℂ) ρ,
      E.H (x+u,w) = localMap (C.Lambda (u,w))),
    ∃ B : BranchJet E.H d x localMap,
      B.change = C ∧ B.source_radius = δ ∧ B.normal_radius = ρ

end Poincare4D.ActualFrameFromThickening
