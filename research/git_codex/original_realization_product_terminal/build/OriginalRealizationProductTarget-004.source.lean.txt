import OriginalCountableMorseDecomposition
import PoincareUniverseLift
import BoundaryEndAdapter

/-! Frozen H9 contract. Only actual Type-0 homotopy-sphere punctures are
requested, with the atlas, smoothness and realization returned by the producer.
The outer conclusion retains the benchmark's arbitrary universe. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.OriginalRealizationTerminal
open ProperCobordism OriginalCountableMorseDecomposition
universe u

/-- The solver may use h, p, the selected smooth atlas and every field of R.
It owes no product on an open set lacking a realization. -/
def OwnRealizationProduct : Prop :=
  ∀ (N : Type) [TopologicalSpace N] [T2Space N] [ChartedSpace Euclidean4 N]
    (h : N ≃ₕ Sphere4) (p : N)
    (c : ChartedSpace Euclidean4 ({p}ᶜ : Set N)),
    letI : ChartedSpace Euclidean4 ({p}ᶜ : Set N) := c;
    ∀ (hc : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set N)),
    letI : IsManifold 𝓘(ℝ,Euclidean4) ∞ ({p}ᶜ : Set N) := hc;
    ∀ (U : Opens ({p}ᶜ : Set N)), OriginalRealization U →
      Nonempty (CappedCylinder (U : Set ({p}ᶜ : Set N)) ≃ₜ
        ({p}ᶜ : Set N) × unitInterval)

def originalRealizationProductTerminal : Prop :=
  OwnRealizationProduct →
    ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M],
      (M ≃ₕ Sphere4) → Nonempty (M ≃ₜ Sphere4)

end Poincare4D.OriginalRealizationTerminal

#check Poincare4D.OriginalRealizationTerminal.originalRealizationProductTerminal
