import ControlledProtectedCurvesTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualControlledBoundarySelfCleaning
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour RelativeReplacement)
open ActualImmersionSelfPairs ActualFiniteTripleExclusion

/-- Actual native unit-circle boundary cleanliness against the WHOLE compact
source. The boundary lies in the protected source; arbitrary finite image
controls and actual target-free compact-support homotopy are outputs.
The full marked original F/g/cap consumer is a subsequent obligation. -/
def controlledBoundarySelfCleaningTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X), ContMDiff IPlane JFour ∞ d →
    ∀ (S U : Set ℂ), IsCompact S → IsOpen U →
    (∀ z∈S, Injective (mfderiv IPlane JFour d z)) →
    (∀ z∈S, JFour.IsInteriorPoint (d z)) →
    NativeSelfTransverse d S → selfTriples d S=∅ → InjOn d (S\U) →
    sphere (0:ℂ) 1⊆S\U →
    ∀ (A : Set X), IsOpen A → MapsTo d U A →
    ∀ (ι : Type) [Fintype ι] (B : ι → Set ℂ) (O : ι → Set X),
    (∀ j, IsCompact (B j)) → (∀ j, IsOpen (O j)) → (∀ j, MapsTo d (B j) (O j)) →
    ∃ β : ℂ → X, ControlledDiskReplacement d β S U A B O ∧
      ∀ x∈sphere (0:ℂ) 1, ∀ z∈S, β x=β z → x=z

end Poincare4D.ActualControlledBoundarySelfCleaning
#print axioms Poincare4D.ActualControlledBoundarySelfCleaning.controlledBoundarySelfCleaningTarget
