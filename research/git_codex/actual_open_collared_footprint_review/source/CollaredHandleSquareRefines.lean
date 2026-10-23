import OriginalCollaredHandleSquareTarget

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualReferenceRelativeAdjunction

/-- A specification comparison ONLY: the proposed strengthened target retains every
original conclusion. Its antecedent is not claimed proved here. -/
theorem originalCollaredHandleSquareTarget_implies_original
    (h : originalCollaredHandleSquareTarget) : originalReferenceCollaredFootprintTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  obtain ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, hmeet⟩ :=
    h A₀ F hends c₂ hc₂ c₃ hc₃ G p₂ hk2 hdome p₃ hk3 η₂ hη₂ η₃ hη₃
  refine ⟨C₂, C₃, H₂, lo₃, hi₃, R₃, L, Θ₂, Θ₃, hs, Os, Ts, h0, h02, ?_⟩
  intro y₀ m₀ h₀ ht hU
  obtain ⟨ξ, Γ, R, e₂, e₃, Fh, Ehκ, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃,
    hsb, _, _, _, hRt, hcap, hwh, hH0, hg, hends', hfaces, hinc⟩ := hmeet y₀ m₀ h₀ ht hU
  obtain ⟨a₂, a₃, law2, law3, _, Q, hQ2, hQ3, hNb⟩ := hfaces
  exact ⟨ξ, Γ, R, e₂, e₃, Fh, negative, ell, Kb, Eb, Hc, Kc₂, Kc₃, Ec₂, Ec₃,
    hsb, hRt, hcap, hwh, hH0, hg, hends', ⟨a₂, a₃, law2, law3, Q, hQ2, hQ3, hNb⟩, hinc⟩

end Poincare4D.ActualReferenceRelativeAdjunction

#print axioms Poincare4D.ActualReferenceRelativeAdjunction.originalCollaredHandleSquareTarget_implies_original
