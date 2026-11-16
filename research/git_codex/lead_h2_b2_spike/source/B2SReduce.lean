import B2SStatements
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open Section10Skeleton
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
  {Z : RelTriad U} {D : BoundaryData Z}

omit [T2Space P] in
theorem allowed_of_reorder {S T : MorseState D} {A : Set ℕ}
    (heq : Crit T = Crit S) (hi : ∀ x ∈ Crit T, Index T x = Index S x)
    (hA : Allowed S A) : Allowed T A := by
  intro x hx
  rw [hi x hx]
  exact hA x (heq ▸ hx)

/-- The funded leaves reduce to the actual relative Morse result, not to a
silently assumed handle presentation. B3's missing bridge is visible below. -/
theorem b2_of_leaves
    (h1 : B2S1 D) (h2 : B2S2 D) (h3 : B2S3 D) (h4 : B2S4)
    (h5 : B2S5) (h6 : B2S6 D) (h7 : B2S7 D) (h8 : B2S8 D)
    (hpi : Pi1Data Z) : RelativeMorse23 D := by
  obtain ⟨S⟩ := h1
  obtain ⟨S',_,ho,_,_⟩ := h2 S
  obtain ⟨T,_,ht,_⟩ := h3 h7 hpi S' ho
  obtain ⟨T',_,hot,heq,hi⟩ := h2 T
  have ht' := allowed_of_reorder heq hi ht
  obtain ⟨R,_,hr,_,_⟩ := h6 h4 h5 h7 hpi T' hot ht'
  obtain ⟨R',_,hr'⟩ := h8.2 h2 h3 h4 h5 h6 h7 hpi R hr
  obtain ⟨F,_,hof,heqf,hif⟩ := h2 R'
  exact ⟨F,allowed_of_reorder heqf hif hr',hof⟩

/-- Exact remaining B3 premise for the literal frozen consumer. -/
theorem consumer_of_leaves {Q : Relative23 Z}
    (h1 : B2S1 D) (h2 : B2S2 D) (h3 : B2S3 D) (h4 : B2S4)
    (h5 : B2S5) (h6 : B2S6 D) (h7 : B2S7 D) (h8 : B2S8 D)
    (hpi : Pi1Data Z) (bridge : PresentationBridge D Q) : Consumer Q :=
  bridge (b2_of_leaves h1 h2 h3 h4 h5 h6 h7 h8 hpi)
end Poincare4D.B2S
