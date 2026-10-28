import OriginalJointMixedMain
import DoublePointPlumbingConsumer

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalIsolatedMixedPlumbing
open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionSelfPairs ActualDoublePointNormalForm ActualDoublePointPlumbing

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Actual closed local plumbing, INSIDE the original source disks and isolated
from ALL other compact original source branches. Native normal bases are free;
no prescribed Whitney framing or orientation sign is asserted. -/
structure IsolatedMixedPlumbing (f g : ℂ → X) (S K : Set ℂ)
    (x y : ℂ) (q : X) where
  plumbing : LocalPlumbing f g x y q
  neighborhood : Set X
  neighborhood_open : IsOpen neighborhood
  center_mem : q∈neighborhood
  neighborhood_chart : neighborhood⊆plumbing.normalForm.chart.source
  left_closed_in : MapsTo (H0 plumbing.normalForm) (closedPolydisk plumbing.radius) neighborhood
  right_closed_in : MapsTo (H1 plumbing.normalForm) (closedPolydisk plumbing.radius) neighborhood
  left_actual_source : ∀ u∈closedBall (0:ℂ) plumbing.radius, x+u∈S
  right_actual_source : ∀ v∈closedBall (0:ℂ) plumbing.radius, y+v∈K
  left_source_isolation : ∀ z∈S, f z∈neighborhood → z∈ball x plumbing.normalForm.radius
  right_source_isolation : ∀ z∈K, g z∈neighborhood → z∈ball y plumbing.normalForm.radius
  left_entire_axis : ∀ z∈S, f z∈neighborhood → plumbing.normalForm.chart (f z)=(z-x,0)
  right_entire_axis : ∀ z∈K, g z∈neighborhood → plumbing.normalForm.chart (g z)=(0,z-y)

/-- Native complementary ORIGINAL tangent planes supply the literal native
mixed difference. This is algebra, with no input model chart or framing. -/
def nativeComplementaryDifferenceTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f g : ℂ → X) (x y : ℂ) (h : g y=f x),
    IsCompl (mfderiv IPlane JFour f x).range
      (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)).range) →
    Surjective (nativeDifference f g x y (f x) rfl h)

/-- Genuine isolation/plumbing producer for the SAME actual parametrizations.
Unique preimages/interior sources are honest generic inputs; the ORIGINAL
consumer must discharge them from its actual mixed-triple/boundary clauses. -/
def isolatedMixedPlumbingTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f g : ℂ → X), ContMDiff IPlane JFour ∞ f → ContMDiff IPlane JFour ∞ g →
    ∀ (S K : Set ℂ), IsCompact S → IsCompact K →
    ∀ (x y : ℂ) (q : X) (hx : f x=q) (hy : g y=q),
    x∈interior S → y∈interior K → JFour.IsInteriorPoint q →
    Surjective (nativeDifference f g x y q hx hy) →
    (∀ z∈S, f z=q → z=x) → (∀ z∈K, g z=q → z=y) →
    Nonempty (IsolatedMixedPlumbing f g S K x y q)

end Poincare4D.ActualOriginalIsolatedMixedPlumbing
#print axioms Poincare4D.ActualOriginalIsolatedMixedPlumbing.nativeComplementaryDifferenceTarget
#print axioms Poincare4D.ActualOriginalIsolatedMixedPlumbing.isolatedMixedPlumbingTarget
