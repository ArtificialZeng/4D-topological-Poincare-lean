import ControlledBoundaryMain
import ControlledReplacementLaws

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualControlledBoundarySelfCleaning
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour RelativeReplacement)
open ActualImmersionSelfPairs ActualFiniteTripleExclusion

/-- Literal original-data consumer: the SAME boundary is fixed pointwise,
all genuinely moved images stay in the caller's free target, and endpoint
finite image constraints are explicit. No successful replacement is input. -/
theorem controlledBoundary_with_consequences :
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
      (∀ x∈sphere (0:ℂ) 1, ∀ z∈S, β x=β z → x=z) ∧
      (∀ x∈sphere (0:ℂ) 1, β x=d x) ∧
      (∀ z, β z≠d z → β z∈A) ∧
      (∀ z q, q∉A → (β z=q ↔ d z=q)) ∧
      (∀ z q, q∉A → β z=q → β =ᶠ[𝓝 z] d) ∧
      ∀ j, MapsTo β (B j) (O j) := by
  intro X _ _ _ _ d hd S U hS hU himm hint htrans hno hprotected hSphere
    A hA hdUA ι _ Bs Os hBs hOs hdBsOs
  obtain ⟨β,hReplacement,hClean⟩ := controlledBoundarySelfCleaningTarget_holds X d hd
    S U hS hU himm hint htrans hno hprotected hSphere A hA hdUA ι Bs Os hBs hOs hdBsOs
  refine ⟨β,hReplacement,hClean,?_,controlled_moved_image hReplacement,
    controlled_forbidden_incidence hReplacement hdUA,
    controlled_forbidden_germ hReplacement hdUA,controlled_endpoint_images hReplacement⟩
  intro x hx
  exact controlled_fixed_value hReplacement x (hSphere hx).2

end Poincare4D.ActualControlledBoundarySelfCleaning
#print axioms Poincare4D.ActualControlledBoundarySelfCleaning.controlledBoundary_with_consequences
