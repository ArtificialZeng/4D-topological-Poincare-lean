import NativeWhitneyAddedMixedCellFamilyTarget
import ClosedMixedPairTarget

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff
namespace Poincare4D.ActualNativeWhitneyCapClosedCells
open ManifoldRelativeImmersion (IPlane JFour)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualImmersionSelfPairs (tangentTransport)
open ActualOriginalIsolatedMixedPlumbing (IsolatedMixedPlumbing)
open ActualOriginalFiniteMixedPlumbing (MixedPairs mixedCell)
open ActualOriginalClosedMixedPairs (ClosedMixedPairRecognition)

abbrev CapInteriorPairs {X : Type} [TopologicalSpace X]
    (β g : ℂ → X) (R : ℝ) := MixedPairs β g (interior complexLens) (closedBall (0 : ℂ) R)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Only interior crossings are indexed. Each physical chart recognizes the
ENTIRE closed Whitney lens and original cap, including their boundary sources. -/
structure CapClosedCellFamily (β g : ℂ → X) (R : ℝ) (Q : Set X) where
  finite_pairs : {p : ℂ × ℂ | p.1 ∈ interior complexLens ∧
    p.2 ∈ closedBall (0 : ℂ) R ∧ β p.1 = g p.2}.Finite
  centers_injective : Injective (fun p : CapInteriorPairs β g R => β p.val.1)
  localData : ∀ p : CapInteriorPairs β g R,
    IsolatedMixedPlumbing β g complexLens (closedBall (0 : ℂ) R) p.val.1 p.val.2 (β p.val.1)
  recognition : ∀ p, ClosedMixedPairRecognition (localData p)
  neighborhoods_disjoint : Pairwise (fun p p' =>
    Disjoint (localData p).neighborhood (localData p').neighborhood)
  cells_disjoint : Pairwise (fun p p' => Disjoint (mixedCell (localData p)) (mixedCell (localData p')))
  left_feet_disjoint : Pairwise (fun p p' => Disjoint
    (closedBall p.val.1 (localData p).plumbing.radius)
    (closedBall p'.val.1 (localData p').plumbing.radius))
  right_feet_disjoint : Pairwise (fun p p' => Disjoint
    (closedBall p.val.2 (localData p).plumbing.radius)
    (closedBall p'.val.2 (localData p').plumbing.radius))
  neighborhoods_protected : ∀ p, Disjoint (localData p).neighborhood
    (β '' frontier complexLens ∪ g '' sphere (0 : ℂ) R ∪ Q)
  compact_support : IsCompact (⋃ p, mixedCell (localData p))
  support_protected : Disjoint (⋃ p, mixedCell (localData p))
    (β '' frontier complexLens ∪ g '' sphere (0 : ℂ) R ∪ Q)

def nativeWhitneyCapClosedCellsTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β g : ℂ → X) (R : ℝ) (Q : Set X),
    ContMDiff IPlane JFour ∞ β → ContMDiff IPlane JFour ∞ g → IsCompact Q →
    {p : ℂ × ℂ | p.1 ∈ interior complexLens ∧
      p.2 ∈ closedBall (0 : ℂ) R ∧ β p.1 = g p.2}.Finite →
    (∀ z ∈ interior complexLens, JFour.IsInteriorPoint (β z)) →
    (∀ z ∈ interior complexLens, ∀ y ∈ closedBall (0 : ℂ) R, ∀ h : g y = β z,
      IsCompl (mfderiv IPlane JFour β z).range
        (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)).range)) →
    (∀ z ∈ interior complexLens, ∀ y ∈ closedBall (0 : ℂ) R, β z = g y →
      y ∈ ball (0 : ℂ) R ∧
      (∀ w ∈ complexLens, β w = β z → w = z) ∧
      (∀ w ∈ closedBall (0 : ℂ) R, g w = g y → w = y) ∧ β z ∉ Q) →
    Nonempty (CapClosedCellFamily β g R Q)

end Poincare4D.ActualNativeWhitneyCapClosedCells
#print axioms Poincare4D.ActualNativeWhitneyCapClosedCells.nativeWhitneyCapClosedCellsTarget
