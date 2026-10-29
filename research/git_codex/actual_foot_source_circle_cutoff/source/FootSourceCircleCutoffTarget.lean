import FootIsotopyAnnularCore
import CollarRadialParameterCore
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFootSourceCircleCutoff
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalFiniteCollars ActualOriginalAttachingCollar
open ActualOriginalFootCell ActualOriginalResidualPlumbingOverlap ActualFootProductIsotopy
open ActualFootIsotopyAnnularControl
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Actual smooth source cutoff, with ONE on an entire positive CLOSED circular
collar. The source circle, radius and original radial parameters remain literal. -/
structure FootSourceCircleCutoff (B : CollarBundle X) (V : Set (ℂ × ℂ))
    (P : FootProductIsotopy B.selected.foot B.selected.product V)
    (A : FootIsotopyAnnularControl B V P) (W : Set ℂ) where
  chi : ℂ → ℝ
  smooth : ContDiff ℝ ∞ chi
  range_I : ∀ z,chi z ∈ Icc (0:ℝ) 1
  compact_tsupport : IsCompact (tsupport chi)
  support_caller_annulus : tsupport chi ⊆ W ∩ sourceAnnulus B.center B.P.plumbing.radius A.width
  support_isotopy_base : tsupport chi ⊆ P.base
  support_old_base : tsupport chi ⊆ B.T.base
  innerWidth : ℝ
  innerWidth_pos : 0 < innerWidth
  innerWidth_lt : innerWidth < A.width
  innerWidth_old_lt : innerWidth < B.selected.collar.room.eps
  one_cthickening : ∀ z ∈ cthickening innerWidth (sphere B.center B.P.plumbing.radius),chi z = 1
  one_radial : ∀ (u : Circle) (cut : ℝ),cut ∈ Icc (-innerWidth) innerWidth →
    chi (B.center+(B.P.plumbing.radius+cut)*(u:ℂ)) = 1

def footSourceCircleCutoffTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (B : CollarBundle X) (V : Set (ℂ × ℂ))
    (P : FootProductIsotopy B.selected.foot B.selected.product V)
    (A : FootIsotopyAnnularControl B V P) (W : Set ℂ),
    IsOpen W → sphere B.center B.P.plumbing.radius ⊆ W →
    Nonempty (FootSourceCircleCutoff B V P A W)

end Poincare4D.ActualFootSourceCircleCutoff
#print axioms Poincare4D.ActualFootSourceCircleCutoff.footSourceCircleCutoffTarget
