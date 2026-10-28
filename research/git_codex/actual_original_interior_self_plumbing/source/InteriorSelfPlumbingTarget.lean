import OriginalClosedMixedPairMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalInteriorSelfPlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualOriginalIsolatedMixedPlumbing ActualDoublePointPlumbing ActualDoublePointNormalForm
open ActualOriginalFiniteMixedPlumbing ActualOriginalClosedMixedPairs
open ActualImmersionSelfPairs ActualFiniteTripleExclusion

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Two genuine disjoint source branches of the SAME original immersed cap.
All other whole-source branches are excluded; whole-source preimage and image
laws include BOTH branches. No prescribed orientation or Whitney framing. -/
structure IsolatedSelfPlumbing (f : ℂ → X) (S : Set ℂ) (x y : ℂ) (q : X) where
  leftSource : Set ℂ
  rightSource : Set ℂ
  left_subset : leftSource⊆S
  right_subset : rightSource⊆S
  branches_disjoint : Disjoint leftSource rightSource
  localData : IsolatedMixedPlumbing f f leftSource rightSource x y q
  recognition : ClosedMixedPairRecognition localData
  whole_source_decomposition : ∀ z∈S, f z∈localData.neighborhood → z∈leftSource∪rightSource
  source_footprints_disjoint : Disjoint (closedBall x localData.plumbing.radius)
    (closedBall y localData.plumbing.radius)
  whole_source_preimage : S∩f ⁻¹' mixedCell localData=
    closedBall x localData.plumbing.radius∪closedBall y localData.plumbing.radius
  whole_model_image : localData.plumbing.normalForm.chart '' (f '' S∩mixedCell localData)=
    leftCore localData.plumbing.radius∪rightCore localData.plumbing.radius

/-- Honest generic two-preimage/INTERIOR producer. Original consumer must
supply these from actual no-self-triples and native self-transversality. -/
def isolatedSelfPlumbingTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f : ℂ → X), ContMDiff IPlane JFour ∞ f →
    ∀ (S : Set ℂ), IsCompact S → ∀ (x y : ℂ) (q : X)
      (hx : f x=q) (hy : f y=q), x≠y → x∈interior S → y∈interior S →
      JFour.IsInteriorPoint q → Surjective (nativeDifference f f x y q hx hy) →
      (∀ z∈S, f z=q → z=x ∨ z=y) → Nonempty (IsolatedSelfPlumbing f S x y q)

/-- This quantifies actual INTERIOR self-pairs only. No assertion that every
self-pair is interior is smuggled in from collar injectivity. -/
def InteriorSelfPlumbingOn (f : ℂ → X) (S : Set ℂ) : Prop :=
  ∀ x∈interior S, ∀ y∈interior S, x≠y → f x=f y →
    Nonempty (IsolatedSelfPlumbing f S x y (f x))

def interiorSelfPlumbingTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f : ℂ → X), ContMDiff IPlane JFour ∞ f → ∀ (S : Set ℂ), IsCompact S →
      (∀ z∈S, JFour.IsInteriorPoint (f z)) →
      NativeSelfTransverse f S → selfTriples f S=∅ → InteriorSelfPlumbingOn f S

end Poincare4D.ActualOriginalInteriorSelfPlumbing
#print axioms Poincare4D.ActualOriginalInteriorSelfPlumbing.isolatedSelfPlumbingTarget
#print axioms Poincare4D.ActualOriginalInteriorSelfPlumbing.interiorSelfPlumbingTarget
