import OriginalInteriorSelfMain
import FiniteProtectedCurveFinal
import ControlledFamilyHomotopy

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualControlledBoundarySelfCleaning
open Set Function Filter Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour RelativeReplacement)
open ActualImmersionSelfPairs ActualFiniteTripleExclusion

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- OUTPUT property: true controlled replacement with actual compact support.
Every time sends that entire chosen support into caller's target-free A,
while all independent finite compact-open constraints are retained. -/
def ControlledDiskReplacement {ι : Type} (d β : ℂ → X) (S U : Set ℂ)
    (A : Set X) (B : ι → Set ℂ) (O : ι → Set X) : Prop :=
  ContMDiff IPlane JFour ∞ β ∧
  (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
  (∀ z∈S, JFour.IsInteriorPoint (β z)) ∧
  NativeSelfTransverse β S ∧ selfTriples β S=∅ ∧ RelativeReplacement d β U ∧
  (selfPairs β S).Finite ∧ ActualPairInvolution β S ∧ (doublePointImages β S).Finite ∧
  ∃ C : Set ℂ, IsCompact C ∧ C⊆U ∧ (∀ z, z∉C → β =ᶠ[𝓝 z] d) ∧
    ∃ H : ContinuousMap (unitInterval × ℂ) X,
      (∀ z, H (0,z)=d z ∧ H (1,z)=β z) ∧
      (∀ t z, z∉C → H (t,z)=d z) ∧
      (∀ t, MapsTo (fun z => H (t,z)) C A) ∧
      ∀ t j, MapsTo (fun z => H (t,z)) (B j) (O j)

/-- Strengthen the EXISTING finite protected-curve master with actual all-time
controls and target-free support confinement. Cleanliness and genericity must
hold for the SAME final map; no successful master/parameter is input. -/
def controlledProtectedCurvesTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X), ContMDiff IPlane JFour ∞ d →
    ∀ (S U : Set ℂ), IsCompact S → IsOpen U →
    (∀ z∈S, Injective (mfderiv IPlane JFour d z)) →
    (∀ z∈S, JFour.IsInteriorPoint (d z)) →
    NativeSelfTransverse d S → selfTriples d S=∅ → InjOn d (S\U) →
    ∀ (m : ℕ) (c : Fin m → ℝ → ℂ), (∀ i, ContDiff ℝ ∞ (c i)) →
    (∀ i, MapsTo (c i) (Icc (0:ℝ) 1) (S\U)) →
    ∀ (A : Set X), IsOpen A → MapsTo d U A →
    ∀ (ι : Type) [Fintype ι] (B : ι → Set ℂ) (O : ι → Set X),
    (∀ j, IsCompact (B j)) → (∀ j, IsOpen (O j)) → (∀ j, MapsTo d (B j) (O j)) →
    ∃ β : ℂ → X, ControlledDiskReplacement d β S U A B O ∧
      ∀ i, ∀ t∈Icc (0:ℝ) 1, ∀ z∈S, β (c i t)=β z → c i t=z

end Poincare4D.ActualControlledBoundarySelfCleaning
#print axioms Poincare4D.ActualControlledBoundarySelfCleaning.controlledProtectedCurvesTarget
