import OriginalSelfPhysicalMain
import FiniteTripleExclusionFinal

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualControlledTripleExclusion
open Set Function Filter Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour RelativeReplacement)
open ActualImmersionSelfPairs ActualFiniteTripleExclusion

/-- From native pairwise self-transversality, actually eliminate triple
coincidences while retaining one final map and genuine supported homotopy with
EVERY-TIME finite compact-open controls. Initial no-self-triples is NOT an input.
The original opposing consumer still has to preserve its full original witness. -/
def controlledTripleExclusionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X), ContMDiff IPlane JFour ∞ d →
    ∀ (S U : Set ℂ), IsCompact S → IsOpen U →
    (∀ z∈S, Injective (mfderiv IPlane JFour d z)) →
    (∀ z∈S, JFour.IsInteriorPoint (d z)) → NativeSelfTransverse d S →
    InjOn d (S \ U) →
    ∀ (ι : Type) [Fintype ι] (B : ι → Set ℂ) (O : ι → Set X),
    (∀ j, IsCompact (B j)) → (∀ j, IsOpen (O j)) →
    (∀ j, MapsTo d (B j) (O j)) →
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (β z)) ∧ RelativeReplacement d β U ∧
      NativeSelfTransverse β S ∧ selfTriples β S=∅ ∧ (selfPairs β S).Finite ∧
      ActualPairInvolution β S ∧ (doublePointImages β S).Finite ∧
      ∃ C : Set ℂ, IsCompact C ∧ C⊆U ∧
        (∀ z, z∉C → β =ᶠ[𝓝 z] d) ∧
        ∃ H : ContinuousMap (unitInterval × ℂ) X,
          (∀ z, H (0,z)=d z ∧ H (1,z)=β z) ∧
          (∀ t z, z∉C → H (t,z)=d z) ∧
          ∀ t j, MapsTo (fun z => H (t,z)) (B j) (O j)

end Poincare4D.ActualControlledTripleExclusion
#print axioms Poincare4D.ActualControlledTripleExclusion.controlledTripleExclusionTarget
