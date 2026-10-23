import ManifoldFiniteFamilyDiskClearing

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Metric
universe u v w
namespace Poincare4D.ActualClearedBoundaryImageGerm
open ManifoldArcRealization.FiniteFamilyDiskClearing

/-- Compactness excludes every remote new branch on one ambient neighborhood. -/
def compactBoundaryImageGermTarget : Prop :=
  ∀ (N : Type u) (M : Type v) [TopologicalSpace N] [CompactSpace N]
    [TopologicalSpace M] [T2Space M] (f g : C(N,M)) (C : Set M),
    (∀ x y, y ∈ C → (g x = y ↔ f x = y)) →
    (∀ x, f x ∈ C → g =ᶠ[𝓝 x] f) →
    ∃ V : Set M, IsOpen V ∧ C ⊆ V ∧
      (∀ y ∈ V, ∀ x, g x = y ↔ f x = y) ∧
      (∀ y ∈ V, (y ∈ range g ↔ y ∈ range f))

/-- The existing complete BoundaryAgreement yields one neighborhood of all
original disk boundaries, with every fiber and the whole range retained. -/
def boundaryAgreementImageGermTarget : Prop :=
  ∀ (N : Type u) (M : Type v) [TopologicalSpace N] [CompactSpace N]
    [TopologicalSpace M] [T2Space M] (ι : Type w) [Fintype ι]
    (f g : C(N,M)) (δ : ι → ℂ → M), BoundaryAgreement f g δ →
    ∃ V : Set M, IsOpen V ∧ boundaries δ ⊆ V ∧
      (∀ y ∈ V, ∀ x, g x = y ↔ f x = y) ∧
      (∀ y ∈ V, (y ∈ range g ↔ y ∈ range f))

end Poincare4D.ActualClearedBoundaryImageGerm
