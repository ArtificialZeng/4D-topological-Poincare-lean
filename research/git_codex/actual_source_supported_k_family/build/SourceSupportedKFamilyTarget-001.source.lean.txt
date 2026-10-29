import OriginalKFootTarget
import FootSourceCircleCutoffCore
import GlobalZeroFixedCutoffCore
import FootSourceTimeJetConsumer
import KIsotopyNativeMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSourceSupportedKFamily
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalFiniteCollars ActualOriginalAttachingCollar
open ActualOriginalFootCell ActualOriginalResidualPlumbingOverlap ActualOriginalFootProduct
open ActualFootProductIsotopy ActualFootSourceCircleCutoff
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

def supportedSourceTime (chi : ℂ → ℝ) (q : ℝ × ℂ) : ℝ :=
  Real.smoothTransition q.1 * chi q.2

def sourceSupportedKFamily (B : CollarBundle X) (chi : ℂ → ℝ)
    (q : ℝ × (ℂ × ℂ)) : ℂ × ℂ :=
  kIsotopy B.selected.product.K B.center
    (Real.smoothTransition q.1 * chi q.2.1,q.2)

/-- Actual supplied cutoff and literal SAME global K-family. Embeddings and
finite/ambient assembly are separate consumers. -/
structure SourceSupportedKFamily (B : CollarBundle X) (Q : OriginalKFootBranch B) (W : Set ℂ) where
  cutoff : FootSourceCircleCutoff B (footDomain B.selected.foot) Q.isotopy Q.annulus W
  joint_smooth : ContDiffOn ℝ ∞ (sourceSupportedKFamily B cutoff.chi)
    (univ ×ˢ (univ ×ˢ ball (0:ℂ) Q.isotopy.radius))
  zero : ∀ (s : ℝ) (z : ℂ),sourceSupportedKFamily B cutoff.chi (s,(z,0)) = (z,0)
  zero_invertible : ∀ (s : ℝ) (z : ℂ),
    (fderiv ℝ (fun p => sourceSupportedKFamily B cutoff.chi (s,p)) (z,0)).IsInvertible
  horizontal : ∀ (s : ℝ) (z a : ℂ),
    fderiv ℝ (fun p => sourceSupportedKFamily B cutoff.chi (s,p)) (z,0) (a,0) = (a,0)
  interior_complete_jet : ∀ (s : ℝ) (z : ℂ),z ∈ Q.isotopy.base →
    fderiv ℝ (fun p => sourceSupportedKFamily B cutoff.chi (s,p)) (z,0) =
      fderiv ℝ (fun p => kIsotopy B.selected.product.K B.center
        (supportedSourceTime cutoff.chi (s,z),p)) (z,0)
  start : ∀ p,sourceSupportedKFamily B cutoff.chi (0,p) = p
  outside_support : ∀ (s : ℝ) (p : ℂ × ℂ),p.1 ∉ tsupport cutoff.chi →
    sourceSupportedKFamily B cutoff.chi (s,p) = p
  joint_identity_germ : ∀ q : ℝ × (ℂ × ℂ),q.2.1 ∉ tsupport cutoff.chi →
    sourceSupportedKFamily B cutoff.chi =ᶠ[𝓝 q] Prod.snd
  exterior_fderiv : ∀ (s : ℝ) (p : ℂ × ℂ),p.1 ∉ tsupport cutoff.chi →
    fderiv ℝ (fun v => sourceSupportedKFamily B cutoff.chi (s,v)) p =
      ContinuousLinearMap.id ℝ (ℂ × ℂ)
  finish_on_one : ∀ p : ℂ × ℂ,cutoff.chi p.1 = 1 →
    sourceSupportedKFamily B cutoff.chi (1,p) = B.selected.product.K p
  finish_closed_collar : ∀ p : ℂ × ℂ,
    p.1 ∈ cthickening cutoff.innerWidth (sphere B.center B.P.plumbing.radius) →
    sourceSupportedKFamily B cutoff.chi (1,p) = B.selected.product.K p
  finish_radial : ∀ (u : Circle) (cut : ℝ),cut ∈ Icc (-cutoff.innerWidth) cutoff.innerWidth →
    ∀ w : ℂ, sourceSupportedKFamily B cutoff.chi
      (1,(B.center+(B.P.plumbing.radius+cut)*(u:ℂ),w)) =
        B.selected.product.K (B.center+(B.P.plumbing.radius+cut)*(u:ℂ),w)
  old_annular_domain : ∀ s : ℝ,
    MapsTo (fun p => sourceSupportedKFamily B cutoff.chi (s,p))
      (sourceAnnulus B.center B.P.plumbing.radius Q.annulus.width ×ˢ ball (0:ℂ) Q.annulus.radius)
      (B.T.base ×ˢ ball (0:ℂ) B.T.radius)

def sourceSupportedKFamilyTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (B : CollarBundle X) (Q : OriginalKFootBranch B) (W : Set ℂ),
    IsOpen W → sphere B.center B.P.plumbing.radius ⊆ W →
    Nonempty (SourceSupportedKFamily B Q W)

end Poincare4D.ActualSourceSupportedKFamily
#print axioms Poincare4D.ActualSourceSupportedKFamily.sourceSupportedKFamilyTarget
