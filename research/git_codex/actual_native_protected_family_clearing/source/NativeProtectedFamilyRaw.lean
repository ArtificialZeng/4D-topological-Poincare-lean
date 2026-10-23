import NativeProtectedFamilyCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualNativeProtectedFamilyClearing
open NativeInteriorWorkingRegion
open ManifoldArcRealization.FiniteFamilyDiskClearing
open ActualProtectedFiniteFamilyClearing

/-- Literal raw original-X consumer; no constructed work-region input. -/
theorem actual_native_protected_finite_family_clearing :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (HN Z : Type) [TopologicalSpace HN] [TopologicalSpace Z] [T2Space Z]
    [CompactSpace Z] [ChartedSpace HN Z] (I : ModelWithCorners ℝ ℂ HN)
    (f : C(Z,X)), Injective f → (∀ x, JFour.IsInteriorPoint (f x)) →
    ContMDiff I JFour ∞ f → (∀ x, IsDiffImmersionAt I JFour f x) →
    ∀ (ι : Type) [Fintype ι] (δ : ι → ℂ → X), (∀ i, Continuous (δ i)) →
    ∀ E : ι → Set ℂ, (∀ i, (E i).Finite) →
    (∀ i, E i ⊆ closedBall (0:ℂ) 1) →
    (∀ i, ContMDiffOn IPlane JFour ∞ (δ i) (E i)ᶜ) →
    (∀ i z, z ∈ closedBall (0:ℂ) 1 → JFour.IsInteriorPoint (δ i z)) →
    (∀ i z, z ∈ closedBall (0:ℂ) 1 → z ∉ E i →
      Injective (mfderiv IPlane JFour (δ i) z) ∧
        ∀ w, w ∈ closedBall (0:ℂ) 1 → δ i w = δ i z → w = z) →
    (∀ i j, i ≠ j → {z : ℂ | ‖z‖ < 1 ∧ δ i z ∈ δ j '' closedBall (0:ℂ) 1}.Finite) →
    ∀ q : ι → ℂ, (∀ i, q i ∈ sphere (0:ℂ) 1) → (∀ i, q i ∉ E i) →
    (∀ i, δ i (q i) ∉ otherDisks δ i) →
    FamilyPosition (I:=I) (J:=JFour) f δ E q →
    ∀ Q : Set X, IsClosed Q →
    (∀ i, {z : ℂ | ‖z‖ < 1 ∧ δ i z ∈ Q}.Finite) →
    (∀ i, δ i (q i) ∉ Q) →
    (∀ i z, z ∈ interiorHits f (δ i) → δ i z ∉ Q) →
    ∀ P : Set Z, (∀ x ∈ P, f x ∈ boundaries δ ∪ Q) →
    ∃ g : C(Z,X), FamilyPosition (I:=I) (J:=JFour) g δ E q ∧
      (∀ i, Disjoint (range g) (δ i '' ball (0:ℂ) 1)) ∧
      Nonempty (f.HomotopyRel g P) ∧ (∀ x ∈ P, g x = f x) ∧
      BoundaryAgreement f g δ ∧ ProtectedAgreement f g Q ∧
      RegularStep (I:=I) (J:=JFour) P f g
 :=
  nativeProtectedFamilyClearingTarget_holds

end Poincare4D.ActualNativeProtectedFamilyClearing
#print axioms Poincare4D.ActualNativeProtectedFamilyClearing.actual_native_protected_finite_family_clearing
