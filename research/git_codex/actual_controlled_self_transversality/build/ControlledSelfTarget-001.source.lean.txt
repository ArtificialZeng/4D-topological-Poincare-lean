import OriginalMixedTripleCapMain
import FiniteSelfTransversalityFinal

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualControlledSelfTransversality
open Set Function Filter Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour RelativeReplacement)
open ActualImmersionSelfPairs

/-- Actual relative self-general position with arbitrary finite compact-open
constraints on EVERY TIME of an actual compactly supported parameter homotopy.
This is a producer for the ORIGINAL opposing disk's missing genericity step;
no successful family, parameter, genericity or homotopy is an input. -/
def controlledSelfTransversalityTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X), ContMDiff IPlane JFour ∞ d →
    ∀ (S U : Set ℂ), IsCompact S → IsOpen U →
    (∀ z∈S, Injective (mfderiv IPlane JFour d z)) →
    (∀ z∈S, JFour.IsInteriorPoint (d z)) → InjOn d (S \ U) →
    ∀ (ι : Type) [Fintype ι] (B : ι → Set ℂ) (O : ι → Set X),
    (∀ j, IsCompact (B j)) → (∀ j, IsOpen (O j)) →
    (∀ j, MapsTo d (B j) (O j)) →
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (β z)) ∧ RelativeReplacement d β U ∧
      NativeSelfTransverse β S ∧ (selfPairs β S).Finite ∧
      ActualPairInvolution β S ∧ (doublePointImages β S).Finite ∧
      ∃ C : Set ℂ, IsCompact C ∧ C⊆U ∧
        (∀ z, z∉C → β =ᶠ[𝓝 z] d) ∧
        ∃ H : ContinuousMap (unitInterval × ℂ) X,
          (∀ z, H (0,z)=d z ∧ H (1,z)=β z) ∧
          (∀ t z, z∉C → H (t,z)=d z) ∧
          ∀ t j, MapsTo (fun z => H (t,z)) (B j) (O j)

end Poincare4D.ActualControlledSelfTransversality
#print axioms Poincare4D.ActualControlledSelfTransversality.controlledSelfTransversalityTarget
