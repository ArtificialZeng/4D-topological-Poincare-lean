import CorrectedFiniteAtlasTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualCorrectedFiniteAtlasNext

/-- Literal complete specification, conditional on a future producer. This is NOT a proof. -/
theorem exactRaw (h : correctedFiniteAtlasTarget) :
  ∀ (n : ℕ) (sign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k, Fin (count k) → Bool)
    (x : CoreFramedTubeBridge.CorrectedNext sign count childSign),
    ∃ e : OpenPartialHomeomorph
        (CoreFramedTubeBridge.CorrectedNext sign count childSign)
        (EuclideanHalfSpace 4),
      x ∈ e.source ∧
      HalfSpaceBoundaryRestriction.Compatible e
        (ActualCorrectedAttachmentBoundary.retainedBoundary sign count childSign) := h

end Poincare4D.ActualCorrectedFiniteAtlasNext

#print axioms Poincare4D.ActualCorrectedFiniteAtlasNext.exactRaw
