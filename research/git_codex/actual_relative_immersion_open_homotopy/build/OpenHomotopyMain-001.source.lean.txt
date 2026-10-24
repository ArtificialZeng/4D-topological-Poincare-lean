import OpenHomotopyCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeImmersionOpenHomotopy
open ManifoldRelativeImmersion

/-- Literal two-container raw consumer, including SAME all-time controlled H. -/
theorem relativeImmersionOpenHomotopy_raw :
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
            ∀ i t z, z ∈ A i → H (t,z) ∈ O i := relativeImmersionOpenHomotopyTarget_holds

/-- Actual empty external family and K=S recover the original complete raw
consumer, so there is no hidden nonempty-index or prechosen-path hypothesis. -/
theorem original_raw_consumer : manifoldRelativeImmersionTarget := by
  intro X _ _ _ _ δ hδ S N U hS hN hU hNU hUS hsmooth himm hinterior
  obtain ⟨d,hd,hi,_hint,hr⟩ := relativeImmersionOpenHomotopyTarget_holds X δ hδ S S N U
    hS hS hN hU Subset.rfl hNU hUS hsmooth himm hinterior Empty
    (fun i=>nomatch i) (fun i=>nomatch i) (fun i=>nomatch i) (fun i=>nomatch i) (fun i=>nomatch i)
  exact ⟨d,hd,hi,controlled_to_relative hr⟩

end Poincare4D.ActualRelativeImmersionOpenHomotopy
#print axioms Poincare4D.ActualRelativeImmersionOpenHomotopy.relativeImmersionOpenHomotopy_raw
#print axioms Poincare4D.ActualRelativeImmersionOpenHomotopy.original_raw_consumer
