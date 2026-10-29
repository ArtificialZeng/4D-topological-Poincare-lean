import ZeroFamilyRoomCore
import ResidualNormalTubeTarget
import FootProductModelCore
import DifferentialGeometry.Topology.Manifold.InverseFunction

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualResidualFamilyPhysicalRoom
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes ActualOriginalFootProduct
open ActualUniformZeroFamilyRoom
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S R : Set ℂ} {U : Set X} {F : FullDiskNormalFamily d S}

/-- The new physical map is SAME H composed with Psi. Its actual derivative is
recorded by the chain rule; this is not a SubcoreTube for the old unchanged H. -/
structure ResidualFamilyPhysicalRoom (T : SubcoreTube F R U)
    (Psi : ℝ × (ℂ × ℂ) → ℂ × ℂ) (rho : ℝ) where
  coordinate : UniformZeroFamilyRoom Psi T.base rho R (T.base ×ˢ ball (0:ℂ) T.radius)
  coordinate_native_smooth : ∀ t ∈ coordinate.time,
    ContMDiffOn (IPlane.prod IPlane) (IPlane.prod IPlane) ∞ (fun p => Psi (t,p))
      (coordinate.base ×ˢ ball (0:ℂ) coordinate.radius)
  coordinate_local_diffeomorph : ∀ t ∈ coordinate.time,
    IsLocalDiffeomorphOn (IPlane.prod IPlane) (IPlane.prod IPlane) ∞ (fun p => Psi (t,p))
      (coordinate.base ×ˢ ball (0:ℂ) coordinate.radius)
  physical_open_embedding : ∀ t ∈ coordinate.time,
    IsOpenEmbedding (fun p : coordinate.base ×ˢ ball (0:ℂ) coordinate.radius => F.H (Psi (t,p.val)))
  physical_native_smooth : ∀ t ∈ coordinate.time,
    ContMDiffOn (IPlane.prod IPlane) JFour ∞ (fun p => F.H (Psi (t,p)))
      (coordinate.base ×ˢ ball (0:ℂ) coordinate.radius)
  physical_local_diffeomorph : ∀ t ∈ coordinate.time,
    IsLocalDiffeomorphOn (IPlane.prod IPlane) JFour ∞ (fun p => F.H (Psi (t,p)))
      (coordinate.base ×ˢ ball (0:ℂ) coordinate.radius)
  physical_full_rank : ∀ t ∈ coordinate.time,∀ p ∈ coordinate.base ×ˢ ball (0:ℂ) coordinate.radius,
    Injective (mfderiv (IPlane.prod IPlane) JFour (fun q => F.H (Psi (t,q))) p)
  physical_image : ∀ t ∈ coordinate.time,
    MapsTo (fun p => F.H (Psi (t,p))) (coordinate.base ×ˢ ball (0:ℂ) coordinate.radius) U
  physical_zero : ∀ t ∈ coordinate.time,∀ z ∈ coordinate.base,F.H (Psi (t,(z,0))) = d z
  physical_chain : ∀ t ∈ coordinate.time,∀ p ∈ coordinate.base ×ˢ ball (0:ℂ) coordinate.radius,
    (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv (IPlane.prod IPlane) JFour (fun q => F.H (Psi (t,q))) p) =
      (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv (IPlane.prod IPlane) JFour F.H (Psi (t,p))).comp
        (fderiv ℝ (fun q => Psi (t,q)) p)
  zero_chain : ∀ t ∈ coordinate.time,∀ z ∈ coordinate.base,
    (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
      mfderiv (IPlane.prod IPlane) JFour (fun q => F.H (Psi (t,q))) (z,0)) =
      (show (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) from
        mfderiv (IPlane.prod IPlane) JFour F.H (z,0)).comp
        (fderiv ℝ (fun q => Psi (t,q)) (z,0))

def residualFamilyPhysicalRoomTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S R : Set ℂ) (U : Set X) (F : FullDiskNormalFamily d S)
    (T : SubcoreTube F R U),IsCompact R →
    ∀ (Psi : ℝ × (ℂ × ℂ) → ℂ × ℂ) (rho : ℝ),0 < rho →
    ContDiffOn ℝ ∞ Psi (univ ×ˢ (univ ×ˢ ball (0:ℂ) rho)) →
    (∀ (t : ℝ) (z : ℂ),Psi (t,(z,0)) = (z,0)) →
    (∀ (t : ℝ) (z : ℂ),(fderiv ℝ (fun p => Psi (t,p)) (z,0)).IsInvertible) →
    Nonempty (ResidualFamilyPhysicalRoom T Psi rho)

end Poincare4D.ActualResidualFamilyPhysicalRoom
#print axioms Poincare4D.ActualResidualFamilyPhysicalRoom.residualFamilyPhysicalRoomTarget
