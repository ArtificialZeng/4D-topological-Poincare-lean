import ChartSupportedExtensionTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteChartSupportedExtensionNext
open Set Metric Topology
open GlobalSelfPlumbing (Ambient)
open FiniteOrientationTransitions (ChartIndex sourceSet chartMap)

/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (hT : finiteChartSupportedExtensionTarget) :
    -- (0) preservation is DERIVED: a homeomorphism fixing Kᶜ maps K onto K, hence sourceSet i onto itself
    (∀ (n : ℕ) (i : ChartIndex n) (K : Set Ambient), K ⊆ sourceSet i → ∀ h : Ambient ≃ₜ Ambient,
      (∀ x ∉ K, h x = x) → (∀ x, x ∈ sourceSet i ↔ h x ∈ sourceSet i) ∧ h '' K = K) ∧
    -- (1)-(4) the extension through the ACTUAL chart on the SAME original finite quotient
    (∀ (n : ℕ) (sign : Fin n → Bool) (i : ChartIndex n) (K : Set Ambient), IsCompact K → K ⊆ sourceSet i →
      ∀ h : Ambient ≃ₜ Ambient, (∀ x ∉ K, h x = x) →
      ∃ (hmem : ∀ p : sourceSet i, h (p : Ambient) ∈ sourceSet i)
        (H : FiniteKinkPlumbing.Space sign ≃ₜ FiniteKinkPlumbing.Space sign),
        -- (1) full pointwise original coordinate marking
        (∀ p : sourceSet i, H (chartMap sign i p) = chartMap sign i ⟨h (p : Ambient), hmem p⟩) ∧
        -- (2) support in the literal compact image, moved closure inside it, the WHOLE physical boundary fixed
        (∀ x, x ∉ chartMap sign i '' (Subtype.val ⁻¹' K) → H x = x) ∧
        IsCompact (chartMap sign i '' (Subtype.val ⁻¹' K)) ∧
        closure {x | H x ≠ x} ⊆ chartMap sign i '' (Subtype.val ⁻¹' K) ∧
        (∀ x ∈ FiniteKinkBoundary.boundarySet sign, H x = x) ∧
        -- (3) inverse pointwise law and inverse fixation
        (∃ hmem' : ∀ p : sourceSet i, h.symm (p : Ambient) ∈ sourceSet i,
          ∀ p : sourceSet i, H.symm (chartMap sign i p) = chartMap sign i ⟨h.symm (p : Ambient), hmem' p⟩) ∧
        (∀ x, x ∉ chartMap sign i '' (Subtype.val ⁻¹' K) → H.symm x = x) ∧
        (∀ x ∈ FiniteKinkBoundary.boundarySet sign, H.symm x = x) ∧
        -- (4) exact image transport for every subset of the chart domain, and genuine disjointness transport
        (∀ A : Set Ambient, A ⊆ sourceSet i →
          H '' (chartMap sign i '' (Subtype.val ⁻¹' A)) = chartMap sign i '' (Subtype.val ⁻¹' (h '' A))) ∧
        (∀ A B : Set Ambient, A ⊆ sourceSet i → B ⊆ sourceSet i → Disjoint (h '' A) B →
          Disjoint (H '' (chartMap sign i '' (Subtype.val ⁻¹' A))) (chartMap sign i '' (Subtype.val ⁻¹' B)))) ∧
    -- (5) local availability: every physical-interior point has an actual chart coordinate with a support ball
    (∀ (n : ℕ) (sign : Fin n → Bool) (x : FiniteKinkPlumbing.Space sign),
      x ∉ FiniteKinkBoundary.boundarySet sign →
      ∃ (i : ChartIndex n) (p : sourceSet i) (r : ℝ), 0 < r ∧ closedBall (p : Ambient) r ⊆ sourceSet i ∧
        chartMap sign i p = x) := hT

end Poincare4D.ActualFiniteChartSupportedExtensionNext

#print axioms Poincare4D.ActualFiniteChartSupportedExtensionNext.exactRaw
