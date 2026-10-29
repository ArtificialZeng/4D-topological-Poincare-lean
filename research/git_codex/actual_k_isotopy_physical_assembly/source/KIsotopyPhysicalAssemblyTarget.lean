import FootIsotopyTarget
import ZeroFamilyRoomCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualKIsotopyPhysicalAssembly
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct
open ActualFootProductIsotopy ActualUniformZeroFamilyRoom

/-- Conditional assembler: the actual native properties of the literal frozen
family are explicit inputs; its physical embedding is proved by the assembler. -/
def kIsotopyPhysicalAssemblyTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (F : FullDiskNormalFamily d S)
    (e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞) (N : Set X)
    (center : ℂ) (r coordRadius : ℝ) (right : Bool)
    (E : FullFootNormalData F e N center r coordRadius right)
    (K : FootProductReparam E) (J : KZeroJetData E K)
    (V : Set (ℂ × ℂ)), IsOpen V →
    (fun z : ℂ => (z,(0:ℂ))) '' closedBall center r ⊆ V →
    ContDiffOn ℝ ∞ (kIsotopy K.K center)
      (univ ×ˢ (ball center J.expanded ×ˢ ball (0:ℂ) K.radius)) →
    (∀ (t : ℝ), ∀ z ∈ ball center J.expanded,
      kIsotopy K.K center (t,(z,0)) = (z,0)) →
    (∀ (t : ℝ), ∀ z ∈ ball center J.expanded,
      (fderiv ℝ (fun p => kIsotopy K.K center (t,p)) (z,0)).IsInvertible) →
    (∀ (t : ℝ), ∀ z ∈ ball center J.expanded, ∀ a : ℂ,
      fderiv ℝ (fun p => kIsotopy K.K center (t,p)) (z,0) (a,0) = (a,0)) →
    (∀ p ∈ ball center J.expanded ×ˢ ball (0:ℂ) K.radius,
      kIsotopy K.K center (0,p) = p) →
    (∀ p ∈ ball center J.expanded ×ˢ ball (0:ℂ) K.radius,
      kIsotopy K.K center (1,p) = K.K p) →
    Nonempty (FootProductIsotopy E K V)

end Poincare4D.ActualKIsotopyPhysicalAssembly
#print axioms Poincare4D.ActualKIsotopyPhysicalAssembly.kIsotopyPhysicalAssemblyTarget
