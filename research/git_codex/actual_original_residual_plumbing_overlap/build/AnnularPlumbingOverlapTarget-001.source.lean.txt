import OriginalResidualTubeForget
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalResidualPlumbingOverlap
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ManifoldRelativeCompletion
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalFiniteSelfPlumbing ActualOriginalJointPlumbing ActualOriginalJointResidual
open ActualOriginalJointWholeSource ActualOriginalResidualBoundary ActualOriginalResidualNormalTubes
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

def sourceAnnulus (c : ℂ) (r eps : ℝ) : Set ℂ := thickening eps (sphere c r)
def axisValue (right : Bool) (u : ℂ) : ℂ × ℂ := if right then (0,u) else (u,0)

/-- SAME tube H and SAME actual plumbing chart; a genuine uniform annular4D
transition with actual local inverses/whole open embedding and original marking. -/
structure AnnularOverlap {d : ℂ → X} {S R : Set ℂ} {U : Set X}
    (F : FullDiskNormalFamily d S) (T : SubcoreTube F R U)
    (e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (N : Set X) (c : ℂ) (r coordRadius : ℝ) (right : Bool) where
  width : ℝ
  width_pos : 0<width
  width_lt : width<r
  normalRadius : ℝ
  normalRadius_pos : 0<normalRadius
  normalRadius_lt : normalRadius<T.radius
  circle_inside : sphere c r⊆sourceAnnulus c r width
  annulus_base : sourceAnnulus c r width⊆T.base
  annulus_coordinate : sourceAnnulus c r width⊆ball c coordRadius
  product_in_tube : sourceAnnulus c r width ×ˢ ball (0:ℂ) normalRadius⊆
    T.base ×ˢ ball (0:ℂ) T.radius
  image_neighborhood : MapsTo F.H (sourceAnnulus c r width ×ˢ ball (0:ℂ) normalRadius) N
  image_chart : MapsTo F.H (sourceAnnulus c r width ×ˢ ball (0:ℂ) normalRadius) e.source
  smooth_transition : ContMDiffOn (IPlane.prod IPlane) ICoord ∞ (e ∘ F.H)
    (sourceAnnulus c r width ×ˢ ball (0:ℂ) normalRadius)
  local_diffeomorph : IsLocalDiffeomorphOn (IPlane.prod IPlane) ICoord ∞ (e ∘ F.H)
    (sourceAnnulus c r width ×ˢ ball (0:ℂ) normalRadius)
  open_embedding : IsOpenEmbedding (fun p : sourceAnnulus c r width ×ˢ ball (0:ℂ) normalRadius =>
    e (F.H p.val))
  zero_formula : ∀ z∈sourceAnnulus c r width,e (F.H (z,0))=axisValue right (z-c)

def AllAnnularOverlaps {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
    (D : ResidualTubePair cap g S C J) : Prop :=
  (∀ p, Nonempty (AnnularOverlap D.capFamily D.capTube
      (J.mixed.localData p).plumbing.normalForm.chart (J.mixed.localData p).neighborhood
      p.val.1 (J.mixed.localData p).plumbing.radius (J.mixed.localData p).plumbing.normalForm.radius false) ∧
    Nonempty (AnnularOverlap D.opposingFamily D.opposingTube
      (J.mixed.localData p).plumbing.normalForm.chart (J.mixed.localData p).neighborhood
      p.val.2 (J.mixed.localData p).plumbing.radius (J.mixed.localData p).plumbing.normalForm.radius true)) ∧
  (∀ q, Nonempty (AnnularOverlap D.capFamily D.capTube
      (J.capSelf.localData q).localData.plumbing.normalForm.chart (J.capSelf.localData q).localData.neighborhood
      (J.capSelf.leftPoint q) (J.capSelf.localData q).localData.plumbing.radius
      (J.capSelf.localData q).localData.plumbing.normalForm.radius false) ∧
    Nonempty (AnnularOverlap D.capFamily D.capTube
      (J.capSelf.localData q).localData.plumbing.normalForm.chart (J.capSelf.localData q).localData.neighborhood
      (J.capSelf.rightPoint q) (J.capSelf.localData q).localData.plumbing.radius
      (J.capSelf.localData q).localData.plumbing.normalForm.radius true)) ∧
  (∀ q, Nonempty (AnnularOverlap D.opposingFamily D.opposingTube
      (J.opposingSelf.localData q).localData.plumbing.normalForm.chart (J.opposingSelf.localData q).localData.neighborhood
      (J.opposingSelf.leftPoint q) (J.opposingSelf.localData q).localData.plumbing.radius
      (J.opposingSelf.localData q).localData.plumbing.normalForm.radius false) ∧
    Nonempty (AnnularOverlap D.opposingFamily D.opposingTube
      (J.opposingSelf.localData q).localData.plumbing.normalForm.chart (J.opposingSelf.localData q).localData.neighborhood
      (J.opposingSelf.rightPoint q) (J.opposingSelf.localData q).localData.plumbing.radius
      (J.opposingSelf.localData q).localData.plumbing.normalForm.radius true))

def leftAnnularOverlapTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f g : ℂ → X) (A B : Set ℂ) (x y : ℂ) (q : X) (P : IsolatedMixedPlumbing f g A B x y q)
    (S : Set ℂ) (F : FullDiskNormalFamily f S) (R : Set ℂ) (U : Set X) (T : SubcoreTube F R U),
    sphere x P.plumbing.radius⊆R → Nonempty (AnnularOverlap F T P.plumbing.normalForm.chart
      P.neighborhood x P.plumbing.radius P.plumbing.normalForm.radius false)

def rightAnnularOverlapTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f g : ℂ → X) (A B : Set ℂ) (x y : ℂ) (q : X) (P : IsolatedMixedPlumbing f g A B x y q)
    (S : Set ℂ) (F : FullDiskNormalFamily g S) (R : Set ℂ) (U : Set X) (T : SubcoreTube F R U),
    sphere y P.plumbing.radius⊆R → Nonempty (AnnularOverlap F T P.plumbing.normalForm.chart
      P.neighborhood y P.plumbing.radius P.plumbing.normalForm.radius true)

end Poincare4D.ActualOriginalResidualPlumbingOverlap
#print axioms Poincare4D.ActualOriginalResidualPlumbingOverlap.leftAnnularOverlapTarget
#print axioms Poincare4D.ActualOriginalResidualPlumbingOverlap.rightAnnularOverlapTarget
