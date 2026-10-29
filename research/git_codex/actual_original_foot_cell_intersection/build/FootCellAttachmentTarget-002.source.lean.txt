import OriginalFootProductForget
import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import Mathlib.Analysis.Normed.Module.RCLike.Real

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFootCell
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionSelfPairs ActualImmersionNormalFrame ActualImmersedNormalThickening ActualNormalTransition
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing ActualDoublePointPlumbing
open ActualOriginalClosedMixedPairs
open ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop ActualOriginalFootProduct
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {f g d : ℂ → X} {A B S : Set ℂ} {x y center : ℂ} {q : X}
  {F : FullDiskNormalFamily d S} {right : Bool}

def cutSource {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
    {N : Set X} {r coordRadius : ℝ}
    {E : FullFootNormalData F e N center r coordRadius right}
    (K : FootProductReparam E) (delta : ℝ) : Set (ℂ × ℂ) :=
  K.base ×ˢ closedBall (0:ℂ) delta

def markedFootMap {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
    {N : Set X} {r coordRadius : ℝ}
    {E : FullFootNormalData F e N center r coordRadius right}
    (K : FootProductReparam E) (delta : ℝ) : Circle × (closedBall (0:ℂ) delta) → X :=
  fun p => F.H (K.K (center+r*(p.1:ℂ),p.2.val))

/-- The ACTUAL physical cell and ambient frontier, with the original circle
parameter and a CLOSED positive normal disk. P,E,K are not reselected. -/
structure FootCellAttachment (P : IsolatedMixedPlumbing f g A B x y q)
    (E : FullFootNormalData F P.plumbing.normalForm.chart P.neighborhood
      center P.plumbing.radius P.plumbing.normalForm.radius right)
    (K : FootProductReparam E) where
  delta : ℝ
  delta_pos : 0<delta
  delta_lt : delta<K.radius
  normal_bound : ∀ w∈closedBall (0:ℂ) delta,‖centerNormal E w‖<P.plumbing.radius
  closed_domain : cutSource K delta⊆K.base ×ˢ ball (0:ℂ) K.radius
  cell_preimage : cutSource K delta ∩ (F.H ∘ K.K) ⁻¹' mixedCell P =
    closedBall center P.plumbing.radius ×ˢ closedBall (0:ℂ) delta
  frontier_preimage : cutSource K delta ∩ (F.H ∘ K.K) ⁻¹' frontier (mixedCell P) =
    sphere center P.plumbing.radius ×ˢ closedBall (0:ℂ) delta
  marked_embedding : IsEmbedding (markedFootMap K delta)
  marked_compact : IsCompact (range (markedFootMap K delta))
  marked_chart : ∀ p : Circle × (closedBall (0:ℂ) delta),
    P.plumbing.normalForm.chart (markedFootMap K delta p)=
      (outputNormalization right).symm (P.plumbing.radius*(p.1:ℂ),centerNormal E p.2.val)
  marked_zero : ∀ u : Circle,
    markedFootMap K delta (u,⟨0,mem_closedBall_self delta_pos.le⟩)=
      d (center+P.plumbing.radius*(u:ℂ))
  marked_range : range (markedFootMap K delta)=
    frontier (mixedCell P) ∩ ((F.H ∘ K.K) '' cutSource K delta)

/-- REAL entire reparametrized annulus lies in the SAME old residual source
product. The actual K-coordinate is retained, with both inverse laws. -/
structure FootResidualOverlap {R : Set ℂ} {U : Set X} {T : SubcoreTube F R U}
    {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
    {N : Set X} {r coordRadius : ℝ}
    (A : AnnularOverlap F T e N center r coordRadius right)
    (E : FullFootNormalData F e N center r coordRadius right)
    (K : FootProductReparam E) where
  width : ℝ
  width_pos : 0<width
  width_lt : width<r
  width_le : width≤A.width
  radius : ℝ
  radius_pos : 0<radius
  radius_lt : radius<K.radius
  source_subset : sourceAnnulus center r width ×ˢ ball (0:ℂ) radius⊆
    K.base ×ˢ ball (0:ℂ) K.radius
  old_domain : MapsTo K.K (sourceAnnulus center r width ×ˢ ball (0:ℂ) radius)
    (T.base ×ˢ ball (0:ℂ) T.radius)
  original_mark : ∀ z∈sourceAnnulus center r width,K.K (z,0)=(z,0)
  parameter_left : ∀ p∈sourceAnnulus center r width ×ˢ ball (0:ℂ) radius,
    standardFootInverse E (actualAnnularCoordinate right e F.H (K.K p))=p
  parameter_right : ∀ p∈K.K '' (sourceAnnulus center r width ×ˢ ball (0:ℂ) radius),
    K.K (standardFootInverse E (actualAnnularCoordinate right e F.H p))=p

def footCellAttachmentTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f g d : ℂ → X) (A B S : Set ℂ) (x y center : ℂ) (q : X)
    (P : IsolatedMixedPlumbing f g A B x y q) (F : FullDiskNormalFamily d S) (right : Bool)
    (E : FullFootNormalData F P.plumbing.normalForm.chart P.neighborhood
      center P.plumbing.radius P.plumbing.normalForm.radius right)
    (K : FootProductReparam E),Nonempty (FootCellAttachment P E K)

def footResidualOverlapTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S R : Set ℂ) (U : Set X)
    (F : FullDiskNormalFamily d S) (T : SubcoreTube F R U)
    (e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (N : Set X) (center : ℂ) (r coordRadius : ℝ) (right : Bool)
    (A : AnnularOverlap F T e N center r coordRadius right)
    (E : FullFootNormalData F e N center r coordRadius right)
    (K : FootProductReparam E),Nonempty (FootResidualOverlap A E K)

end Poincare4D.ActualOriginalFootCell
#print axioms Poincare4D.ActualOriginalFootCell.footCellAttachmentTarget
#print axioms Poincare4D.ActualOriginalFootCell.footResidualOverlapTarget
