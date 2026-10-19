import BufferedManifoldSelection
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Compactness.LocallyCompact

/-! Specification-only type check. No proof of this contract is asserted. -/
noncomputable section
set_option autoImplicit false
open Set Poincare4D

namespace CrossBatchS2Contract

universe u v

/-- Proposed finite producer, not a theorem. All holes are the supplied original
chart images. The only coverage assumptions are previous-stage facts. -/
def OriginalAnnularBufferSpec : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] [T2Space M]
    {ι : Type v} [Finite ι]
    (K : CompactExhaustion M) (n : ℕ)
    (old : ι → OpenPartialHomeomorph Euclidean4 M) (ρ : ι → ℝ)
    (χ : OpenPartialHomeomorph Euclidean4 M) (C₀ : Set Euclidean4) (D : Set M),
    (∀ i, Metric.closedBall (0 : Euclidean4) 1 ⊆ (old i).source) →
    (∀ i, 0 < ρ i ∧ ρ i < 1 / 2) →
    IsCompact C₀ → C₀ ⊆ χ.source →
    χ '' C₀ ⊆ interior (K (n + 3)) →
    (K (n + 1) \ (⋃ i, old i '' Metric.ball 0 (ρ i))) ⊆ D →
    (∀ i, old i '' (Metric.closedBall 0 1 \ Metric.ball 0 (ρ i)) ⊆ D) →
    let H : Set M := ⋃ i, old i '' Metric.ball 0 (ρ i)
    let F : Set M := ⋃ i, old i '' Metric.closedBall 0 (2 * ρ i)
    let O : Set M := ⋃ i, old i '' Metric.ball 0 ((1 + 2 * ρ i) / 2)
    let C : Set Euclidean4 := C₀ \ χ ⁻¹' (interior (K (n + 1)) ∪ O)
    IsCompact C ∧
    ∃ U B : Set Euclidean4,
      IsOpen U ∧ IsCompact B ∧ C ⊆ U ∧ U ⊆ B ∧ B ⊆ χ.source ∧
      χ '' B ⊆ interior (K (n + 3)) \ (K n ∪ F) ∧
      ((χ '' C₀) \ H) ⊆ D ∪ χ '' C

#check OriginalAnnularBufferSpec
#check exists_compact_between
#check CompactExhaustion.subset_interior_succ
#check DS055BufferedManifoldSelection.exists_buffered_manifold_cell_selection
#print axioms OriginalAnnularBufferSpec

end CrossBatchS2Contract
