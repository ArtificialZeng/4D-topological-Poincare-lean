import KZeroJetCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualKIsotopyNativeZeroJet
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct
open ActualFootProductIsotopy
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S : Set ℂ} {F : FullDiskNormalFamily d S}
  {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
  {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}

/-- Actual analytic inputs for the SAME literal frozen K isotopy, on the
expanded source ball supplied by the actual K zero-jet producer. -/
structure KIsotopyNativeZeroJet
    (E : FullFootNormalData F e N center r coordRadius right)
    (K : FootProductReparam E) (J : KZeroJetData E K) where
  joint_smooth : ContDiffOn ℝ ∞ (kIsotopy K.K center)
    (univ ×ˢ (ball center J.expanded ×ˢ ball (0:ℂ) K.radius))
  zero : ∀ (t : ℝ), ∀ z ∈ ball center J.expanded,
    kIsotopy K.K center (t,(z,0)) = (z,0)
  invertible : ∀ (t : ℝ), ∀ z ∈ ball center J.expanded,
    (fderiv ℝ (fun p => kIsotopy K.K center (t,p)) (z,0)).IsInvertible
  horizontal : ∀ (t : ℝ), ∀ z ∈ ball center J.expanded, ∀ a : ℂ,
    fderiv ℝ (fun p => kIsotopy K.K center (t,p)) (z,0) (a,0) = (a,0)
  start : ∀ p, kIsotopy K.K center (0,p) = p
  finish : ∀ p, kIsotopy K.K center (1,p) = K.K p

def kIsotopyNativeZeroJetTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (F : FullDiskNormalFamily d S)
    (e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞) (N : Set X)
    (center : ℂ) (r coordRadius : ℝ) (right : Bool)
    (E : FullFootNormalData F e N center r coordRadius right) (K : FootProductReparam E)
    (J : KZeroJetData E K), Nonempty (KIsotopyNativeZeroJet E K J)

end Poincare4D.ActualKIsotopyNativeZeroJet
#print axioms Poincare4D.ActualKIsotopyNativeZeroJet.kIsotopyNativeZeroJetTarget
