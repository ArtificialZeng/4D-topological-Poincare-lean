import ManifoldCompletionConsumer

/-! Two compact containers and arbitrary finite open controls for the SAME
relative homotopy. This strengthens the analytic consumer; it does not provide
original C3 extension, its attaching collar, or the Freedman conclusion. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRelativeImmersionOpenHomotopy
open Set Function Filter Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour)

def relativeImmersionOpenHomotopyTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (δ : ℂ → X), Continuous δ →
    ∀ (S K N U : Set ℂ), IsCompact S → IsCompact K → IsCompact N → IsOpen U →
      K ⊆ S → N ⊆ U → U ⊆ S →
      (∀ z, z ∉ N → ContMDiffAt IPlane JFour ∞ δ z) →
      (∀ z ∈ K, z ∉ U → Injective (mfderiv IPlane JFour δ z)) →
      (∀ z ∈ S, JFour.IsInteriorPoint (δ z)) →
      ∀ (ι : Type) [Fintype ι] (A : ι → Set ℂ) (O : ι → Set X),
      (∀ i, IsCompact (A i)) → (∀ i, IsOpen (O i)) →
      (∀ i, MapsTo δ (A i) (O i)) →
      ∃ d : ℂ → X, ContMDiff IPlane JFour ∞ d ∧
        (∀ z ∈ K, Injective (mfderiv IPlane JFour d z)) ∧
        (∀ z ∈ S, JFour.IsInteriorPoint (d z)) ∧ Continuous d ∧
        ∃ C : Set ℂ, IsCompact C ∧ C ⊆ U ∧
          (∀ z, z ∉ C → d =ᶠ[𝓝 z] δ) ∧
          ∃ H : ContinuousMap (unitInterval × ℂ) X,
            (∀ z, H (0,z) = δ z ∧ H (1,z) = d z) ∧
            (∀ t z, z ∉ U → H (t,z) = δ z) ∧
            ∀ i t z, z ∈ A i → H (t,z) ∈ O i

end Poincare4D.ActualRelativeImmersionOpenHomotopy
#print Poincare4D.ActualRelativeImmersionOpenHomotopy.relativeImmersionOpenHomotopyTarget
