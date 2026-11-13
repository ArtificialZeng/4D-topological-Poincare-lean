import IdealStages
import NullStarLikeRel
import IdealAmbientLocalizationTarget
noncomputable section
set_option autoImplicit false
open Set Topology
open Poincare4D Poincare4D.BingShrinking
namespace Review
-- Statement signatures only: these declarations prove no pasting/selection theorem.
def closedCoverPasting : Prop :=
  ∀ {X Y ι : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (R : ι → Set X) (S : ι → Set Y),
    (∀ i, IsClosed (R i)) → (∀ i, IsClosed (S i)) →
    LocallyFinite R → LocallyFinite S → (⋃ i, R i) = univ → (⋃ i, S i) = univ →
    ∀ e : ∀ i, ↥(R i) ≃ₜ ↥(S i),
    (∀ i j x (hi : x ∈ R i) (hj : x ∈ R j),
      (e i ⟨x, hi⟩ : Y) = (e j ⟨x, hj⟩ : Y)) →
    (∀ i j x (hi : x ∈ R i), (e i ⟨x, hi⟩ : Y) ∈ S j → x ∈ R j) →
    ∃ H : X ≃ₜ Y, ∀ i (x : ↥(R i)), H x = (e i x : Y)

def restrictedNullity : Prop :=
  ∀ {X Y : Type} [MetricSpace X] (f : X → Y) (S : Set Y),
    (∀ δ : ℝ, 0 < δ → (LargeFiberValues f δ).Finite) →
    ∀ δ : ℝ, 0 < δ →
      (LargeFiberValues (fun x : ↥(f ⁻¹' S) => (⟨f x, x.property⟩ : ↥S)) δ).Finite

def avoidingLevels : Prop :=
  ∀ (M : Set ℝ), M.Countable → ∀ B : ℝ,
    ∃ a : ℕ → ℝ, StrictAnti a ∧ Filter.Tendsto a Filter.atTop (nhds 0) ∧
      B < a 0 ∧ (∀ n, 0 < a n ∧ a n ∉ M)

-- Ambient-independent frontier bookkeeping once strict nesting is available.
def frontierSeparation : Prop :=
  ∀ {X ι κ : Type} [TopologicalSpace X] (R : ι → Set X) (T : κ → Set X),
    (∀ i, IsClosed (R i)) → (Pairwise fun i j => Disjoint (R i) (R j)) →
    (∀ k, ∃ i, T k ⊆ interior (R i)) →
      ∀ i, Disjoint (frontier (R i)) (⋃ k, T k)
end Review
