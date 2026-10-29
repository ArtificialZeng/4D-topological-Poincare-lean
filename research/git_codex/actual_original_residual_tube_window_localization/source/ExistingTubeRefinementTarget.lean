import OriginalOpenWindowForget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalTubeWindows
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

def actualTubeDomain {d : ℂ → X} {S R : Set ℂ} {U : Set X}
    {F : FullDiskNormalFamily d S} (T : SubcoreTube F R U) : Set (ℂ × ℂ) :=
  T.base ×ˢ ball (0:ℂ) T.radius

def actualTubeImage {d : ℂ → X} {S R : Set ℂ} {U : Set X}
    {F : FullDiskNormalFamily d S} (T : SubcoreTube F R U) : Set X :=
  F.H '' actualTubeDomain T

/-- SAME F/H/free frame/complete jet and SAME compact residual, inside OLD
source product/radius. No residual contractibility assumption. -/
structure ExistingTubeRefinement {d : ℂ → X} {S R : Set ℂ} {U : Set X}
    {F : FullDiskNormalFamily d S} (T : SubcoreTube F R U) (V : Set X) where
  tube : SubcoreTube F R V
  base_old : tube.base⊆T.base
  radius_old : tube.radius<T.radius
  product_old : actualTubeDomain tube⊆actualTubeDomain T
  image_old : actualTubeImage tube⊆actualTubeImage T

def existingTubeRefinementTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S R : Set ℂ) (U : Set X) (F : FullDiskNormalFamily d S)
    (T : SubcoreTube F R U),IsCompact R → ∀ V : Set X,IsOpen V → d '' R⊆V →
    Nonempty (ExistingTubeRefinement T V)

end Poincare4D.ActualOriginalTubeWindows
#print axioms Poincare4D.ActualOriginalTubeWindows.existingTubeRefinementTarget
