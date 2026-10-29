import FootIsotopyTarget
import ControlledCollarShrinkTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFootIsotopyAnnularControl
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalFiniteCollars
open ActualOriginalResidualPlumbingOverlap ActualFootProductIsotopy
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Positive annular room for the SAME literal isotopy and old residual tube.
The input P is a full-foot isotopy certificate, never old-tube whole-foot room. -/
structure FootIsotopyAnnularControl (B : CollarBundle X) (V : Set (ℂ × ℂ))
    (P : FootProductIsotopy B.selected.foot B.selected.product V) where
  width : ℝ
  width_pos : 0 < width
  width_lt : width < B.selected.overlap.width
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt : radius < P.radius
  radius_old_lt : radius < B.selected.overlap.radius
  source_subset : sourceAnnulus B.center B.P.plumbing.radius width ×ˢ ball (0:ℂ) radius ⊆
    P.base ×ˢ ball (0:ℂ) P.radius
  old_domain : ∀ t ∈ Icc (0:ℝ) 1,
    MapsTo (fun p => kIsotopy B.selected.product.K B.center (t,p))
      (sourceAnnulus B.center B.P.plumbing.radius width ×ˢ ball (0:ℂ) radius)
      (B.T.base ×ˢ ball (0:ℂ) B.T.radius)

def footIsotopyAnnularControlTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (B : CollarBundle X) (V : Set (ℂ × ℂ))
    (P : FootProductIsotopy B.selected.foot B.selected.product V),
    Nonempty (FootIsotopyAnnularControl B V P)

end Poincare4D.ActualFootIsotopyAnnularControl
#print axioms Poincare4D.ActualFootIsotopyAnnularControl.footIsotopyAnnularControlTarget
